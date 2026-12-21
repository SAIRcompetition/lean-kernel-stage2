import Spec

/-!
# Lean Kernel Challenge problem `ggm` — complete example

A complete proof of `Statement` (see `Spec.lean`): the GGM tree of a pseudorandom generator is a
pseudorandom function.

## Source

The proof is the library's own. cslib-frontier
(https://github.com/cslib-community/cslib-frontier, commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, Apache 2.0 license, author Samuel Schlesinger)
proves this statement as `Cslib.Crypto.PseudorandomGenerator.ggm` in
`CslibFrontier/Crypto/Computational/GGM/Security.lean`, the module that `Spec.lean` imports, and
the example cites that theorem.

The library's proof follows Goldreich–Goldwasser–Micali, Section 3.3. It truncates the generator
to its first two labels, replaces the tree level by level with lazily sampled random labels, and
turns an adversary that distinguishes two neighbouring levels into one test of the generator
(`Cslib.Crypto.GGM.reduction`, with the exact loss in `Cslib.Crypto.GGM.reduction_advantage` in
`CslibFrontier/Crypto/Computational/GGM/Reduction.lean`). The loss is the product of two powers
of two, each the least one that is at least 2 and above its bound: the seed length for the first,
the adversary's query budget for the second. The loss is polynomial.

The score of this example is the cost of checking the library's proof with everything it
depends on.
-/

namespace Submission

theorem main : Statement := @Cslib.Crypto.PseudorandomGenerator.ggm

end Submission
