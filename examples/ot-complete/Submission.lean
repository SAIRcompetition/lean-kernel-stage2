import Spec

/-!
# Lean Kernel Challenge problem `ot-complete` — complete example

A complete proof of `Statement` (see `Spec.lean`): 1-out-of-4 oblivious transfer is complete for
semi-honest multi-party computation of polynomial-time functionalities.

## Source

The proof is the library's own. cslib-frontier
(https://github.com/cslib-community/cslib-frontier, commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, Apache 2.0 license, author Samuel Schlesinger)
proves this statement as
`Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime` in
`CslibFrontier/Crypto/Protocols/MPC/PolyTime.lean`, the module that `Spec.lean` imports, and the
example cites that theorem.

The library's proof follows Goldreich, Sections 7.3 and 7.5.2. It compiles the polynomial-time
functionality into a polynomial-time constructible family of Boolean circuits, evaluates each
circuit gate by gate on XOR shares (the GMW protocol), reduces a multiplication of shared bits
among `m` parties to two-party multiplications, one per pair of parties, and each of those to one
1-out-of-4 oblivious transfer, and composes the simulators
(`Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_gmwOT14Randomized` in
`CslibFrontier/Crypto/Protocols/MPC/Composition.lean`). It then shows that the protocol family
and the simulator families run in probabilistic polynomial time.

The score of this example is the cost of checking the library's proof with everything it
depends on.
-/

namespace Submission

theorem main : Statement :=
  @Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime

end Submission
