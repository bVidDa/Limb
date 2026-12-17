//! Lazy `Blind` acceleration session with strict pure-β guards and transparent `limb-eval`
//! fallback. Zero floats. `wasm32`-clean.

use crate::cursor::{
    build_applied_continuation, build_cps_tuple, decode_church_at, encode_church_bounded,
    match_projection_at, unwrap_bridged, TermRef,
};
use crate::recognize::{recognize_compiled_pid_at, CompiledPid};
use blind_bigint::{BitBudget, Nat as BlindNat};
use blind_core::{Pool, PoolConfig};
use limb_codec::prelude::is_valid_closed;
use limb_codec::{Limits, Node as LimbNode, Status};
use limb_eval::Engine;
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use std::collections::HashMap;
use std::sync::Arc;

const MAX_PID_CACHE_ENTRIES: usize = 256;
const MAX_NESTED_NAT_DEPTH: usize = 32;

fn charge_steps(remaining: &mut u64, ticks: &BigUint) -> Option<u64> {
    let needed = ticks.to_u64()?.max(1);
    if needed > *remaining {
        return None;
    }
    *remaining -= needed;
    Some(needed)
}

/// Result of evaluating a `limb_codec::Node` tree through [`BlindSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalOutcome {
    pub status: Status,
    pub nodes: Vec<LimbNode>,
    pub steps: u64,
    pub accelerated: bool,
}

/// Evaluate a recognized [`CompiledPid`] for `ticks` iterations on `inputs` (length `pid.width`)
/// via `blind_core::Pool::evaluate`, enforcing the pool's configured [`BitBudget`].
pub fn try_eval_compiled_pid(
    pid: &CompiledPid,
    inputs: &[BigUint],
    ticks: &BigUint,
    pool: &mut Pool,
) -> Option<Vec<BigUint>> {
    if inputs.len() != pid.width {
        return None;
    }
    let budget = pool.config().bit_budget;
    budget.check_value_bits(ticks.bits()).ok()?;
    for v in inputs {
        budget.check_value_bits(v.bits()).ok()?;
    }
    if ticks.is_zero() {
        return Some(inputs.to_vec());
    }
    let ir_in: Vec<BlindNat> = pid
        .ir_to_reg
        .iter()
        .map(|&reg| {
            if reg < pid.width {
                BlindNat::from_biguint(inputs[reg].clone())
            } else {
                BlindNat::ZERO
            }
        })
        .collect();
    let res = pool
        .evaluate(
            &pid.ir,
            &ir_in,
            &BlindNat::from_biguint(ticks.clone()),
            None,
        )
        .ok()?;
    let mut out = inputs.to_vec();
    for (k, val) in res.values.into_iter().enumerate() {
        let reg = pid.ir_to_reg[k];
        if reg < pid.width {
            out[reg] = val.to_biguint();
        }
    }
    Some(out)
}

/// Persistent evaluation session pairing `blind_core::Pool` (for recognized compiled Blind PIDs)
/// with `limb_eval::Engine` (for transparent pure-β fallback) and a bounded PID IR cache.
pub struct BlindSession {
    pool: Pool,
    engine: Engine,
    cache: HashMap<Vec<LimbNode>, Arc<CompiledPid>>,
}

impl Default for BlindSession {
    fn default() -> Self {
        Self::new()
    }
}

impl BlindSession {
    /// Create a session with a safe default [`PoolConfig`] (`max_value_bits = 1 << 20`).
    #[must_use]
    pub fn new() -> Self {
        Self::with_pool_config(PoolConfig::default())
    }

    /// Create a session with an explicit `blind_core::PoolConfig`.
    #[must_use]
    pub fn with_pool_config(config: PoolConfig) -> Self {
        Self {
            pool: Pool::new(config),
            engine: Engine::default(),
            cache: HashMap::new(),
        }
    }

    /// Create a session with a custom [`BitBudget`] guard against runaway bigint growth.
    #[must_use]
    pub fn with_bit_budget(bit_budget: BitBudget) -> Self {
        Self::with_pool_config(PoolConfig {
            bit_budget,
            ..PoolConfig::default()
        })
    }

    #[must_use]
    pub fn pool(&self) -> &Pool {
        &self.pool
    }

    pub fn pool_mut(&mut self) -> &mut Pool {
        &mut self.pool
    }

    #[must_use]
    pub fn engine(&self) -> &Engine {
        &self.engine
    }

    pub fn engine_mut(&mut self) -> &mut Engine {
        &mut self.engine
    }

    #[must_use]
    pub fn cached_pids(&self) -> usize {
        self.cache.len()
    }

    /// Normalize a preorder `limb_codec::Node` tape, accelerating recognized compiled `Blind` PID
    /// applications when inputs satisfy strict pure-β Church numeral validation and outputs fit
    /// within `limits.steps`, `limits.nodes`, and `BitBudget`, otherwise falling back transparently
    /// to `limb-eval`. Guarantees `outcome.steps <= limits.steps`.
    pub fn normalize_tree(&mut self, input: &[LimbNode], limits: Limits) -> Option<EvalOutcome> {
        if limits.context == 0 && limits.steps > 0 && is_valid_closed(input) {
            if let Some(outcome) = self.try_accelerate_root(input, limits) {
                return Some(outcome);
            }
        }
        let mut out = Vec::new();
        let (status, steps) = self.engine.normalize_tree(input, limits, &mut out)?;
        Some(EvalOutcome {
            status,
            nodes: out,
            steps,
            accelerated: false,
        })
    }

    fn resolve_closed_pid(&mut self, closed: Vec<LimbNode>) -> Option<Arc<CompiledPid>> {
        if let Some(hit) = self.cache.get(&closed) {
            return Some(Arc::clone(hit));
        }
        let parsed = Arc::new(recognize_compiled_pid_at(&closed, TermRef::root(), 0)?);
        if self.cache.len() >= MAX_PID_CACHE_ENTRIES {
            self.cache.clear();
        }
        self.cache.insert(closed, Arc::clone(&parsed));
        Some(parsed)
    }

    fn resolve_pid_ref(
        &mut self,
        ns: &[LimbNode],
        r: TermRef,
        depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>],
    ) -> Option<Arc<CompiledPid>> {
        if let Some(v) = r.as_var(ns) {
            return pid_env
                .get(usize::try_from(v).ok()?)?
                .as_ref()
                .map(Arc::clone);
        }
        self.resolve_closed_pid(r.extract_closed_at(ns, depth)?)
    }

    fn try_accelerate_root(&mut self, ns: &[LimbNode], limits: Limits) -> Option<EvalOutcome> {
        let mut remaining = limits.steps;
        if let Some(res) = self.try_eval_term(ns, TermRef::root(), 0, &[], limits, &mut remaining) {
            return Some(res);
        }
        let (body, pid_refs) = unwrap_bridged(ns)?;
        let p = u64::try_from(pid_refs.len()).ok()?;
        let mut remaining = limits.steps.checked_sub(p)?;
        let mut pid_env = Vec::with_capacity(pid_refs.len());
        let mut any_pid = false;
        for r in pid_refs {
            let resolved = r
                .extract_closed_at(ns, 0)
                .and_then(|c| self.resolve_closed_pid(c));
            any_pid |= resolved.is_some();
            pid_env.push(resolved);
        }
        any_pid
            .then(|| self.try_eval_term(ns, body, p, &pid_env, limits, &mut remaining))
            .flatten()
    }

    fn eval_nat_arg(
        &mut self,
        ns: &[LimbNode],
        r: TermRef,
        depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>],
        nest: usize,
        remaining_steps: &mut u64,
    ) -> Option<BigUint> {
        if let Some(n) = decode_church_at(ns, r, depth) {
            self.pool
                .config()
                .bit_budget
                .check_value_bits(n.bits())
                .ok()?;
            return Some(n);
        }
        if nest >= MAX_NESTED_NAT_DEPTH {
            return None;
        }
        let (outputs, cont_opt) =
            self.eval_pid_call(ns, r, depth, pid_env, nest + 1, remaining_steps)?;
        let j = match_projection_at(ns, cont_opt?, outputs.len(), depth)?;
        Some(outputs[j].clone())
    }

    fn eval_pid_call(
        &mut self,
        ns: &[LimbNode],
        expr: TermRef,
        depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>],
        nest: usize,
        remaining_steps: &mut u64,
    ) -> Option<(Vec<BigUint>, Option<TermRef>)> {
        let (head, args) = expr.unroll_apps(ns);
        if args.is_empty() {
            return None;
        }
        if args.len() == 2 || args.len() == 3 {
            let saved = *remaining_steps;
            if let Some(res) =
                self.try_eval_multitick(ns, head, &args, depth, pid_env, nest, remaining_steps)
            {
                return Some(res);
            }
            *remaining_steps = saved;
        }
        // Single-tick `P c_0..c_{W-1} [K]`; helper-wrapped `P = (λh_0. ...) H_0` sits 1 App above `head`.
        let (pid, call_args) = if let Some(pid) = self.resolve_pid_ref(ns, head, depth, pid_env) {
            (pid, &args[..])
        } else if args.len() >= 2 && head.rem_k(ns).is_some_and(|k| k >= 1) {
            let pid_app = expr.nth_left_app(ns, args.len() - 1)?;
            (
                self.resolve_pid_ref(ns, pid_app, depth, pid_env)?,
                &args[1..],
            )
        } else {
            return None;
        };
        if call_args.len() != pid.width && call_args.len() != pid.width + 1 {
            return None;
        }
        let mut inputs = Vec::with_capacity(pid.width);
        for &arg in &call_args[..pid.width] {
            inputs.push(self.eval_nat_arg(ns, arg, depth, pid_env, nest, remaining_steps)?);
        }
        let one = BigUint::from(1u8);
        charge_steps(remaining_steps, &one)?;
        let outputs = try_eval_compiled_pid(&pid, &inputs, &one, &mut self.pool)?;
        Some((outputs, call_args.get(pid.width).copied()))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_eval_multitick(
        &mut self,
        ns: &[LimbNode],
        head: TermRef,
        args: &[TermRef],
        depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>],
        nest: usize,
        remaining_steps: &mut u64,
    ) -> Option<(Vec<BigUint>, Option<TermRef>)> {
        let (step_ref, init_ref) = (args[0], args[1]);
        if step_ref.rem_k(ns)? != 1 || init_ref.rem_k(ns)? != 1 {
            return None;
        }
        let (s_ref, p_ref) = step_ref.peel_lam(ns)?.as_app(ns)?;
        if s_ref.as_var(ns) != Some(depth) {
            return None;
        }
        let inner_d = depth.checked_add(1)?;
        let pid = self.resolve_pid_ref(ns, p_ref, inner_d, pid_env)?;
        let (k_ref, init_args) = init_ref.peel_lam(ns)?.unroll_apps(ns);
        if k_ref.as_var(ns) != Some(depth) || init_args.len() != pid.width {
            return None;
        }
        let ticks = self.eval_nat_arg(ns, head, depth, pid_env, nest, remaining_steps)?;
        let mut inputs = Vec::with_capacity(pid.width);
        for &ia in &init_args {
            inputs.push(self.eval_nat_arg(ns, ia, inner_d, pid_env, nest, remaining_steps)?);
        }
        charge_steps(remaining_steps, &ticks)?;
        let outputs = try_eval_compiled_pid(&pid, &inputs, &ticks, &mut self.pool)?;
        Some((outputs, args.get(2).copied()))
    }

    fn try_eval_term(
        &mut self,
        ns: &[LimbNode],
        expr: TermRef,
        depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>],
        limits: Limits,
        remaining_steps: &mut u64,
    ) -> Option<EvalOutcome> {
        let (outputs, cont_opt) =
            self.eval_pid_call(ns, expr, depth, pid_env, 0, remaining_steps)?;
        let used_steps = limits.steps.checked_sub(*remaining_steps)?;
        match cont_opt {
            Some(k_ref) => {
                if let Some(j) = match_projection_at(ns, k_ref, outputs.len(), depth) {
                    let nodes = encode_church_bounded(&outputs[j], limits.nodes)?;
                    return Some(EvalOutcome {
                        status: Status::Normal,
                        nodes,
                        steps: used_steps,
                        accelerated: true,
                    });
                }
                let k_closed = k_ref.extract_closed_at(ns, depth)?;
                let applied = build_applied_continuation(&k_closed, &outputs, limits.nodes)?;
                let k_limits = Limits {
                    steps: *remaining_steps,
                    ..limits
                };
                let mut out = Vec::new();
                let (status, k_steps) = self.engine.normalize_tree(&applied, k_limits, &mut out)?;
                let total_steps = used_steps.checked_add(k_steps)?;
                (status == Status::Normal && total_steps <= limits.steps).then_some(EvalOutcome {
                    status,
                    nodes: out,
                    steps: total_steps,
                    accelerated: true,
                })
            }
            None => Some(EvalOutcome {
                status: Status::Normal,
                nodes: build_cps_tuple(&outputs, limits.nodes)?,
                steps: used_steps,
                accelerated: true,
            }),
        }
    }
}
