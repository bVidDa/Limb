# Format Specification (`nuevo-lambda`)

- **Format Identifier:** `"nuevo-lambda"`
- **Gamma Threshold (`GAMMA`):** `8`
- **Application Sentinel (`APP`):** `u64::MAX`

## 1. Preorder Compressed Tree (`&[Node]`)

A λ-term is represented as a contiguous preorder array of `Node { k: u64, v: u64, right: usize }`:

- `k`: number of λ-abstractions immediately wrapping this node.
- `v == APP`: binary application `L R`. Its left child starts at `index + 1` and its right child starts at `right`.
- `v != APP`: bound variable represented by **De Bruijn level** (0-based from the outermost binder: `0 <= v < depth`, where `depth` is the cumulative sum of `k` along the root-to-node path).
  - Conversion to 0-based De Bruijn index: `idx = depth - 1 - v`.
  - Conversion to 1-based BLC index: `blc_idx = depth - v`.

Closedness invariant: every variable node at cumulative binder depth `D` satisfies `v < D` (so at initial `depth = 0`, the root must have `k >= 1` if it is a variable).

## 2. Bijection `N <-> Λ` (`decode_nat` / `encode_nat`)

Decoding consumes a single natural number `n >= 0` while maintaining a stack of open holes `(depth, more)` initialized to `[(initial_depth, false)]`. A hole is **non-terminal** (`more = true`) when another hole remains on the stack after popping it, and **terminal** (`more = false`) when it is the last open hole.

### 2.1 Prefix Header (`< 8` consecutive λs)

Let `d` be the current binder depth:

- **If `more == true`:**
  `(q, r) = divmod(n, d + 2)`
  - `r < d`   -> `Var(r)`, remaining state becomes `q`.
  - `r == d`  -> `Lam`, increment `d += 1`, continue with `q`.
  - `r == d+1`-> `App`, push right hole `(d, more)` then recurse into left hole `(d, true)` with `q`.
- **If `more == false` (terminal hole):**
  - If `n < d`: `Var(n)`, done (remaining state `0`).
  - Else `(q, r) = divmod(n - d, 2)`:
    - `r == 0` -> `Lam`, increment `d += 1`, continue with `q`.
    - `r == 1` -> `App`, push right hole `(d, false)` then recurse into left hole `(d, true)` with `q`.

### 2.2 Run-Length Elias-Gamma Header (`>= 8` consecutive λs)

After reading `GAMMA = 8` consecutive `Lam` steps, the remaining lambda count `s >= 0` is decoded via Elias-gamma from `p = c + 1` (where `c` is the current quotient):

```text
z = v_2(p)                       // trailing zeros of p
t = (p >> (z + 1)) mod 2^z
s = (2^z - 1) + t                // extra lambdas beyond 8
h = p >> (2*z + 1)               // remaining state after total k = 8 + s lambdas
D = d_after_8 + s
```

After the gamma jump, the next constructor cannot be `Lam` (maximality of the λ-run):
- **If `more == true`:** `(q, r) = divmod(h, D + 1)`: `r < D => Var(r)`, `r == D => App`.
- **If `more == false`:** if `h < D => Var(h)`, else `App` with remaining state `q = h - D`.

Encoding (`encode_nat`) is the exact right-to-left reverse of these affine steps (each decision multiplies the accumulator by its base `m` and adds residue `r`), yielding a strict bijection between `N` and closed λ-terms up to α-equivalence.

## 3. Signed Zigzag Mapping (`Z <-> N`)

Signed identifiers (`Id`) map bijectively to natural ranks (`Rank`):
- `z >= 0  <->  n = 2*z`
- `z <  0  <->  n = -2*z - 1`

## 4. Affine Progression Theorem

Because every non-terminal prefix step composes affine maps `x -> m*x + r`, any partial context `F[□]` whose single remaining hole `□` sits at the rightmost (terminal) position satisfies:

```text
encode_nat(F[T]) = a + b * encode_nat_at_depth(T, d_hole)
```

with exact positive stride `b` and offset `a` determined solely by `F`. Consequently, normal-order β-reductions whose contractum preserves or discards an arbitrary rightmost subterm `q` compile directly into exact integer progressions `a + b*q -> c + e*q`.

## 5. Golden Reference Vectors

| Nat (`Rank`) | Signed (`Id`) | Preorder `Node`s | Standard λ-term |
|---:|---:|---|---|
| `0` | `0` | `[Var(k=1, v=0)]` | `λx. x` (`I`) |
| `1` | `-1` | `[App(0, right=2), Var(1,0), Var(1,0)]` | `I I` |
| `441` | `-221` | `Ω = (λx. x x)(λx. x x)` | `Ω` (divergent, 1-step cycle) |
| `1794` | `897` | `[Var(k=9, v=0)]` | `λ^9. 0` (exercises `GAMMA = 8`) |
| `21185` | `-10593` | `K_I Ω` | normalizes to `0` (`I`) in 1 β-step |

## 6. Binary Lambda Calculus (BLC) Interop

BLC uses prefix-free bit strings with 1-based De Bruijn indices:
- `00` -> `λ M`
- `01` -> `M N`
- `1^{i}0` -> variable with 1-based De Bruijn index `i >= 1` (`level = depth - i`).

`limb-codec` parses and formats BLC directly to/from `Vec<Node>` in linear time without converting through `BigUint` LIDs.
