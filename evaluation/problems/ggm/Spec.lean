import CslibFrontier.Crypto.Computational.GGM.Security

/-!
# Lean Kernel Challenge problem `ggm` — SPEC (trusted, locked)

The Goldreich–Goldwasser–Micali theorem: a pseudorandom generator gives a
pseudorandom function by the binary tree construction (O. Goldreich,
S. Goldwasser, S. Micali, *How to Construct Random Functions*, 1986, Section 3
and Theorem 3; Katz–Lindell, Section 8.5; Boneh–Shoup, Theorem 4.10).

The statement is copied verbatim from cslib-frontier: the hypotheses and the
conclusion are unchanged. It is written here as a definition of type `Prop`,
so the theorem's binders become `∀`/`→`, and the library's namespace is
replaced by an `open` line. The definitions are imported from the library,
not copied.

Source: cslib-frontier (https://github.com/cslib-community/cslib-frontier),
commit `99409442a349630ed854b4ff20ec0ab6e2d4e219`, theorem
`Cslib.Crypto.PseudorandomGenerator.ggm` in
`CslibFrontier/Crypto/Computational/GGM/Security.lean` (Copyright (c) 2026
Samuel Schlesinger, released under the Apache 2.0 license).

The definitions, all from cslib-frontier:

* `PseudorandomGenerator generator length`
  (`CslibFrontier/Crypto/Computational/PseudorandomGenerator.lean`): a
  deterministic polynomial-time `generator` that maps every seed of `n` bits
  to `length n > n` bits, and whose output on a uniform seed no probabilistic
  polynomial-time test distinguishes from `length n` uniform bits with more
  than negligible advantage.
* `GGM.eval generator seed query`
  (`CslibFrontier/Crypto/Computational/GGM/Evaluation.lean`): the tree
  evaluator. It starts at `seed` and reads `query` from left to right; at each
  bit it expands the current label `s` with the generator and keeps the first
  `|s|` bits of the output for `false` and the next `|s|` bits for `true`.
* `PseudorandomFunction family`
  (`CslibFrontier/Crypto/Computational/PseudorandomFunction.lean`):
  `family key query` is computable in polynomial time, maps a key and a query
  of `n` bits to `n` bits, and no probabilistic polynomial-time adversary with
  adaptive oracle access distinguishes `family key`, for a uniform key of `n`
  bits, from a uniformly random function with more than negligible advantage.

Efficient computation is by a deterministic multi-tape Turing machine and
adversaries are uniform probabilistic polynomial-time machines, as defined in
the library.
-/

open Cslib.Crypto in
/-- **The GGM theorem** (cslib-frontier, `Cslib.Crypto.PseudorandomGenerator.ggm`). If `generator`
is a pseudorandom generator whose output on a seed of `n` bits has at least `2 * n` bits, then
the GGM tree evaluator `GGM.eval generator` is a pseudorandom function. The evaluator uses only
the first `2 * n` output bits. The hypothesis is `2 * n ≤ length n` and not `length n = 2 * n`
because a pseudorandom generator stretches every seed length, including `n = 0`. -/
def Statement : Prop :=
  ∀ {generator : List Bool → List Bool} {length : ℕ → ℕ},
    PseudorandomGenerator generator length → (∀ n, 2 * n ≤ length n) →
    PseudorandomFunction (GGM.eval generator)
