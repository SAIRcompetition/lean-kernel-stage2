# Goldreich–Goldwasser–Micali (`ggm`)

## Problem Statement

Prove the Goldreich–Goldwasser–Micali theorem (Goldreich, Goldwasser and
Micali, *How to Construct Random Functions*, J. ACM 1986, Theorem 3;
Katz–Lindell, *Introduction to Modern Cryptography*, Section 8.5; Boneh–Shoup,
*A Graduate Course in Applied Cryptography*, Theorem 4.10): a pseudorandom
generator gives a pseudorandom function by the binary tree construction.

Let `G` be a generator that maps a seed of `n` bits to at least `2n` bits, and
write `G_0(s)` and `G_1(s)` for the first and the second `n` bits of `G(s)`.
The tree function with key `s` is

```text
F_s(x_1 … x_n) = G_{x_n}( … G_{x_2}( G_{x_1}(s) ) … ).
```

The theorem: if `G` is a pseudorandom generator, then `F` is a pseudorandom
function. That is, no probabilistic polynomial-time adversary that queries
its oracle adaptively can tell `F_s`, for a uniform key `s` of `n` bits, from
a uniformly random function on `n`-bit strings, except with negligible
advantage.

The statement is fixed and general: every generator and every output length
function.

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/ggm/Spec.lean). It uses Lean
4.37.0-rc1 with the pinned libraries cslib-frontier, CSLib and Mathlib.

## The Lean Statement

The statement is copied verbatim from cslib-frontier (see
[Source of the Statement](#source-of-the-statement)). With the docstring
omitted:

```lean
import CslibFrontier.Crypto.Computational.GGM.Security

open Cslib.Crypto in
def Statement : Prop :=
  ∀ {generator : List Bool → List Bool} {length : ℕ → ℕ},
    PseudorandomGenerator generator length → (∀ n, 2 * n ≤ length n) →
    PseudorandomFunction (GGM.eval generator)
```

The definitions are cslib-frontier's; they are imported, not copied. The main
ones, with docstrings omitted:

```lean
-- CslibFrontier/Crypto/Computational/GGM/Evaluation.lean, namespace Cslib.Crypto.GGM
def selectChild (width : ℕ) (expansion : List Bool) (bit : Bool) : List Bool :=
  if bit then (expansion.drop width).take width else expansion.take width

def child (generator : List Bool → List Bool) (seed : List Bool) (bit : Bool) : List Bool :=
  selectChild seed.length (generator seed) bit

def eval (generator : List Bool → List Bool) (seed query : List Bool) : List Bool :=
  query.foldl (child generator) seed

-- CslibFrontier/Crypto/Computational/PseudorandomGenerator.lean, namespace Cslib.Crypto
structure PseudorandomGenerator (generator : List Bool → List Bool) (length : ℕ → ℕ) : Prop where
  polyTime : ComputableInPolyTime generator encBits encBits
  length_eq : ∀ word, (generator word).length = length word.length
  stretch : ∀ n, n < length n
  secure : (PRG.wordFamily generator length).Secure IsPPTBitStringTest

-- CslibFrontier/Crypto/Computational/PseudorandomFunction.lean, namespace Cslib.Crypto
structure PseudorandomFunctionOver (inLen outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) : Prop where
  polyTime : ComputableInPolyTime (fun pair => family pair.1 pair.2)
    (encProd encBits encBits) encBits
  length_eq : ∀ key query, query.length = inLen key.length →
    (family key query).length = outLen key.length
  secure : Game.Indistinguishable
    (fun adversary n => ProbComp.eval (prfRealGame inLen family adversary n))
    (fun adversary n => ProbComp.eval (prfIdealGame inLen outLen adversary n))
    (IsOraclePPT encBool)

abbrev PseudorandomFunction (family : List Bool → List Bool → List Bool) : Prop :=
  PseudorandomFunctionOver id id family
```

- Bit strings are lists of Booleans. `GGM.eval generator seed query` is
  `F_seed(query)`: it starts at `seed` and reads `query` from left to right;
  at each bit it applies the generator to the current label `s` and keeps the
  first `|s|` bits of the output for `false` and the next `|s|` bits for
  `true`.
- `ComputableInPolyTime f enc enc'` says that a deterministic multi-tape
  Turing machine computes `f` on the given encodings in polynomial time.
- `PseudorandomGenerator generator length` has four parts: the generator is
  computable in polynomial time; a seed of `n` bits gives `length n` bits;
  `n < length n` for every `n`; and the output on a uniform seed of `n` bits
  is indistinguishable from `length n` uniform bits. A test is one
  probabilistic polynomial-time machine that receives `n` in unary and the
  word, and its advantage must be negligible in `n`
  (`Cslib.Crypto.PRG.wordFamily_secure_iff` gives this reading of `secure`).
- `PseudorandomFunction family` has three parts: `family key query` is
  computable in polynomial time; a key and a query of `n` bits give `n`
  bits; and the real and the ideal game are indistinguishable. In the real
  game (`prfRealGame`) a uniform key of `n` bits is drawn and a query `q` of
  `n` bits is answered by `family key q`. In the ideal game (`prfIdealGame`)
  a uniform function from `n`-bit strings to `n`-bit strings is drawn and `q`
  is answered by its value. In both games a query of another length is
  answered by the empty word.
- The adversary is one probabilistic polynomial-time oracle machine
  (`IsOraclePPT`) that receives `n` in unary, has its own random bits and
  chooses each query after seeing the earlier answers.
  `Game.Indistinguishable` says that for every such adversary the difference
  between its acceptance probabilities in the two games is `Negligible`: as a
  function of `n` it is eventually smaller than every inverse polynomial.

The second hypothesis, `2 * n ≤ length n`, gives the two children of a node.
The evaluator uses only the first `2n` output bits. The hypothesis is an
inequality and not `length n = 2 * n` because the library's generator
stretches every seed length, including `n = 0`.

## Source of the Statement

| Library | File | Name |
| --- | --- | --- |
| cslib-frontier | `CslibFrontier/Crypto/Computational/GGM/Security.lean` | `Cslib.Crypto.PseudorandomGenerator.ggm` |

The statement is from
[cslib-frontier](https://github.com/cslib-community/cslib-frontier) at commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, which is a pinned dependency of
this problem. The theorem's hypotheses and conclusion are copied unchanged,
character for character. The differences are in the wrapping:

- The statement here is a definition of type `Prop` with its own docstring and
  no proof, so the theorem's binders become `∀` and `→`, and the names of the
  two hypotheses (`hgenerator`, `hdouble`) are dropped.
- The library's module header and namespace `Cslib.Crypto` are replaced by a
  plain import and an `open` line.

Related results:

| Library | File | Theorem | What it states |
| --- | --- | --- | --- |
| cslib-frontier | `CslibFrontier/Crypto/Computational/GGM/Security.lean` | `Cslib.Crypto.GGM.pseudorandomFunction_of_indistinguishable` | The same conclusion for a polynomial-time generator with exactly `2n` output bits whose output is indistinguishable from uniform |
| cslib-frontier | same file | `Cslib.Crypto.PseudorandomGenerator.exists_pseudorandomFunction` | Every pseudorandom generator gives a pseudorandom function: the generator is cut to `n + 1` output bits, stretched to `2n + 1` bits, and used in the tree |
| cslib-frontier | `CslibFrontier/Crypto/Computational/GGM/Reduction.lean` | `Cslib.Crypto.GGM.reduction_advantage` | The exact loss of the reduction from an adversary with a query bound to one test of the generator |
| cslib-frontier | `CslibFrontier/Crypto/Game/Hybrid.lean` | `Cslib.Crypto.Game.advantage_hybrid_le_sum` | Hybrid argument: the end-to-end advantage is at most the sum of the adjacent advantages |
| cslib-frontier | `CslibFrontier/Crypto/Computational/Hybrid/Sequence.lean` | `Cslib.Crypto.sequenceTest_gap` | Distinguishing `k` independent samples reduces to distinguishing one, as an exact identity |
| VCVio | `VCVio/StateSeparating/Hybrid.lean` | `QueryImpl.Stateful.advantage_hybrid` | Hybrid argument for a sequence of stateful oracle handlers |
| EasyCrypt | `theories/encryption/Hybrid.ec` | `Hybrid`, `Hybrid_restr` | Hybrid argument for `q` adaptive oracle calls, as an exact identity with factor `q` |
| EasyCrypt | `theories/crypto/GlobalHybrid.ec` | `hybrid_gen` | Hybrid argument for an indexed sequence of games |
| Mathlib | `Mathlib/Topology/MetricSpace/Pseudo/Basic.lean` | `dist_le_range_sum_dist` | The triangle inequality along a sequence, the inequality behind every hybrid argument |

We found no statement of the GGM theorem in Mathlib, CSLib or VCVio. The
[problem index](README.md#existing-formalizations) gives the library versions.

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the library lemmas and
tactic-generated helpers a proof uses; the closure of `Statement` and the fixed
set form a floor that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.ggm.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#evaluation-process) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
You may use the import closure of the module that `Spec.lean` imports, from
the pinned cslib-frontier, CSLib and Mathlib, and no imports outside it.

That closure contains the library's own proof,
`Cslib.Crypto.PseudorandomGenerator.ggm`. Citing it is a valid submission; it
is the complete example, and it scores what the example scores. A better
score needs a proof that the kernel checks with less work: for instance a
proof that depends on fewer or smaller library declarations, or a different
argument. The [shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/ggm/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/ggm/Submission.lean) cites the library
theorem, so its proof is the library's. That proof follows the original
paper, Section 3.3:

- The generator is truncated to its first `2n` output bits, which changes
  neither the tree function nor the generator's security.
- The tree is replaced level by level: in hybrid `j` the labels at depth `j`
  are sampled lazily, uniform and independent, one for each prefix that a
  query reaches, and the levels below are computed with the generator. Hybrid
  `0` is the real game and hybrid `n` is the ideal game.
- An adversary with a polynomial bound on its number of queries that
  distinguishes two neighbouring hybrids distinguishes that many independent
  generator outputs from uniform words, and by a second hybrid argument one
  output from one uniform word. The reduction guesses the level and the
  position, each in a range that is a power of two: the least power of two
  that is at least 2 and above `n`, and the same for the query bound. Its
  advantage is the adversary's divided by the product of the two ranges
  (`Cslib.Crypto.GGM.reduction_advantage`).
- The reduction runs in probabilistic polynomial time, so the generator's
  security makes the adversary's advantage negligible.

Install Git, Python 3.9+, and `elan`, then run from the repository root:

```bash
cd problems/ggm
python3 setup.py
lake build
```

Setup prepares the pinned dependencies and initially needs network access; it
downloads the complete Mathlib cache. The first `lake build` compiles the CSLib
and cslib-frontier modules that `Spec.lean` imports, which takes several
minutes.
Edit only `Submission.lean`. Warnings are errors in the participant package, so
the starter's `sorry` fails `lake build` until the proof is complete.
`lake build` checks the proof, not official acceptance or score. See the
[participant guide](../../problems/ggm/README.md) and
[optional kernel evaluation](../../evaluation/README.md).
