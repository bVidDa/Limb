# A type check for two 43-bit BLC programs

The [43-bit comparison][comparison] recorded 14 closed inputs left open by
Limb at [d684526][baseline]. The [census fallback](../crates/limb-ait/src/census/typed.rs)
recognizes two of them by typing a beta reduct. The table below also points
to external arguments for the other twelve.

## Why the check works

Let T(0) be a base type and T(i+1) = T(i) → T(i). Assign the root relative
level zero. A single traversal checks the following conditions.

* At a lambda of level r, assign its parameter and body level r−1.
* At an application of level r, check the function at r+1 and the argument at r.
* At a variable, require the level assigned by its binder.

Every decrease passes through a lambda. Adding the number of lambdas in the
term to every level makes them all nonnegative. Now the rules above are
exactly instances of the abstraction, application and variable rules of
simple type theory. Repeated subterms can receive different types at
different occurrences. Each individual binder has one type throughout its
scope.

By strong normalization of simply typed lambda calculus, a successful
reduct has a beta-normal form. Prepending the finite reduction proves that
the input has a normal form too. The input can still admit other infinite
reductions, as when a constant function discards a looping argument.

The check runs only after the existing Phase B prover returns unknown.
It tries the input and up to three complete developments using
`limb_prove::fast::dev`, subject to the configured round budget. Each typing
pass accepts at most 256 opcodes. Failure leaves the input open. For example,
λx.x x is already normal but cannot pass this typing test.

The census records an unmeasured normal form (`SizeRank::Unknown`) and
credits no beta steps. A development may contract several redexes. The
check uses no eta conversion and produces no size certificate, exact
Busy Beaver score or Lean proof. It leaves `limb prove` and the BLC
certificate format unchanged.

## The two examples

Write application left-associatively. With

    L = λf x. f (f (λz. f x z))
    M = λf x. f (f (λz. x z))
    G = λx. x (x M)
    A = M (M M)

the first typed example below develops to L L L in one round. The second
develops to G G, then G (G M), then A (A M). The last round contracts the
inner and outer redexes in one development. Both L and M admit every
T(i) for i ≥ 3. Give f type T(i−1) and x type T(i−2). Consequently every
application tree over L and M also admits every such type, by taking the
function one level higher than the argument.

The fast tests check both development counts and compare every positive
answer through 22 bits with direct normal-order evaluation. The optional
second command also runs the full Phase B search on the two 43-bit inputs.

    cargo test --release -p limb-ait --lib census::typed
    cargo test --release -p limb-ait --lib census::typed -- --ignored

## Original inputs and proof references

The question here is existence of a **full beta-normal form**. The two
typed rows are handled in this change. The remaining rows document
Lambweh's results for comparison and possible future certificate work.
The table is independent of the implementation.

| Original BLC | Normal form | Argument |
|---|---|---|
| `0001000101101010000001100101101100110001110` | No | [Flow analysis][flow] |
| `0001100100011010000110000111001011100011010` | No | [Syntactic weight][weight] |
| `0100010110101000000111001110000101111011010` | Yes | [Typed reduct][typed], 1 development |
| `0100011010000101100000000110010111101011010` | No | [Non-erasing induction][last], turns |
| `0100011010000101100000000111100110011101010` | No | [Non-erasing induction][last], wrappers |
| `0100011010000101100000011100111010000110110` | Yes | [Even Church numerals][blocks], pusher pairs |
| `0100011010000101100001011100011001110100010` | No | [Forwarding][relay], left |
| `0100011010000101100001110010111000110100010` | No | [Threshold induction][relay], even |
| `0100011010000110000101011100011001110100010` | No | [Forwarding][relay], right |
| `0100011010000110000101100000011100111010110` | Yes | [Even Church numerals][blocks], alternating list |
| `0100011010000110000101110010111000110100010` | No | [Threshold induction][relay], odd |
| `0100011010000110000110000101100000111110110` | No | [Flow analysis][flow] |
| `0100011010000110010110000000011110011101010` | No | [Non-erasing induction][last], composition |
| `0100011010000110011000000111001110000111010` | Yes | [Typed reduct][typed], 3 developments |

To replay the external arguments in [Lambweh][lambweh], use Python 3.10+
in a separate checkout at the linked revision. The first command checks
eleven cases, including beta-only alternatives for the two typed rows.
The second rediscovers and checks the remaining three. These are Python
checks of mathematical rules, separate from Limb's Lean verifier.

    python3 verify_joint43.py
    python3 finish43.py --discover

[baseline]: https://github.com/bVidDa/Limb/tree/d684526ef4251484065b0332c2cf70b672a81344
[lambweh]: https://github.com/rain-1/lambweh/tree/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17
[comparison]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/33-comparison.md
[flow]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/11-census.md#following-just-the-neutral-arguments-that-matter
[weight]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/weight.py
[typed]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/32-beta-types.md
[blocks]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/26-even-blocks.md
[relay]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/27-relay.md
[last]: https://github.com/rain-1/lambweh/blob/c3c94c14da2e5583d0e6127e17ed31e1dc8c6e17/reports/34-nonerasing.md
