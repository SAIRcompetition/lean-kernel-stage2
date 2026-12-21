# Goldreich–Goldwasser–Micali (`ggm`)

*Stage 2 initial problem.*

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
4.37.0 with the pinned libraries cslib-frontier, CSLib and Mathlib.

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

`Statement` is copied verbatim from cslib-frontier.

| Item | Library | Link |
| --- | --- | --- |
| Statement and proof | cslib-frontier | [`Cslib.Crypto.PseudorandomGenerator.ggm`](https://github.com/cslib-community/cslib-frontier/blob/99409442a349630ed854b4ff20ec0ab6e2d4e219/CslibFrontier/Crypto/Computational/GGM/Security.lean#L73) |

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
and [resource limits](../evaluation.md#environment) apply.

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
score needs a proof that the kernel checks with less work. The [shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/ggm/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/ggm/Submission.lean) cites the library
theorem.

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
