# Evaluation Semantics

## 1. Normal-Order Strong β-Reduction (No η)

`limb` implements **leftmost-outermost (normal-order) strong β-reduction** on untyped λ-terms, strictly **without η-conversion**:

- A β-redex is an application `(λ. M) N`.
- The **leftmost-outermost** redex is the first redex encountered in preorder traversal (descending into the operator before the operand, and descending under λ-binders).
- Contracting `(λ. M) N` substitutes `N` for the variable bound by `λ` inside `M` with capture-avoiding De Bruijn level/index adjustment.
- A term is in **β-normal form** iff it contains no β-redex anywhere (including underneath λ-abstractions).
- η-equivalences such as `λf. λx. f x` vs `λf. f` are **never** collapsed.

## 2. Logical vs Physical Step Accounting

Advanced evaluators (`Need`, `Dag`, `Grammar`) share subterms or compress repeated contractions, so they may execute far fewer physical machine operations than naive substitution. Every evaluator MUST still report **exact logical normal-order β-contraction counts** whenever a term normalizes within limits:

- Example: on the `strong-reduction-tests` corpus (`1,197` cases), the exact sum of logical β-contractions is `271,895,000,490,864,801`.
- If a logical step counter exceeds `u64` (e.g., hyper-exponential Church towers), symbolic grammar analysis reports the exact symbolic structure (`N(2^(2^k))`) rather than wrapping or silently truncating.

## 3. Classification Status (`Status`)

Every bounded reduction returns one of four statuses:

- `Status::Normal`: reached β-normal form within `(max_steps, max_nodes)`.
- `Status::Steps`: hit `max_steps` before reaching normal form (inconclusive).
- `Status::Nodes`: intermediate or extracted structure exceeded `max_nodes` (inconclusive).
- `Status::Cycle`: provably non-terminating via sound cycle / self-embedding detection (e.g., exact term recurrence or sound minimal-spine / grammar divergence).

## 4. Soundness Rule

- `Status::Normal` MUST emit the exact β-normal form.
- `Status::Cycle` MUST NEVER fire on a normalizing term. Any speculative pattern is strictly forbidden from returning `Status::Cycle`.
- All evaluators (`Machine`, `Need`, `Dag`, `Engine`, `batch`) MUST agree on `Status::Normal` outputs and logical step counts on every shared test vector.
