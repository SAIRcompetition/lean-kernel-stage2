# Birthday bound (`birthday`)

## Problem Statement

Prove the birthday bound in both directions (Katz–Lindell, *Introduction to
Modern Cryptography*, Appendix A.4; Boneh–Shoup, *A Graduate Course in Applied
Cryptography*, Appendix B.1). When `q` values are drawn independently and
uniformly from a set of size `N` and `q(q − 1)` is small compared with `N`,
two of them are equal with probability about `q(q − 1) / 2N`. The statement
has two halves:

1. **Upper bound.** When an algorithm makes at most `q` queries to a random
   oracle, chosen adaptively, two distinct inputs that it queried receive the
   same answer with probability at most `q(q − 1) / 2N`, where `N` is the size
   of the smallest answer set.
2. **Lower bound.** `q` independent samples from any distribution on a set of
   size `N` are all distinct with probability at most
   `N(N − 1)⋯(N − q + 1) / N^q`. So two of them are equal with probability at
   least `1 − N(N − 1)⋯(N − q + 1) / N^q`. This is the exact collision
   probability for the uniform distribution, so the bound cannot be improved.

The lower bound implies the usual closed forms. Since
`N(N − 1)⋯(N − q + 1) / N^q = ∏_{i<q} (1 − i/N) ≤ e^(−q(q − 1) / 2N)`, the
collision probability is at least `1 − e^(−q(q − 1) / 2N)` (Boneh–Shoup,
Theorem B.1(i) for the uniform distribution and Corollary B.2 for every
distribution), and for `q(q − 1) ≤ 2N` it is at least
`(1 − 1/e) · q(q − 1) / 2N`, because `1 − e^(−x) ≥ (1 − 1/e) x` on `[0, 1]`.
In that range the collision probability of independent uniform samples is
therefore between `1 − 1/e ≈ 0.63` times the union bound `q(q − 1) / 2N` and
the union bound itself. These consequences are not part of the statement.

The statement is fixed and general: every oracle family, every algorithm and
every query bound in the first half; every finite set, every distribution and
every number of samples in the second.

This is a proof problem. A computation problem has two parts: an algorithm
(`impl` with its proof) and the kernel reduction that is measured on hidden
inputs. A proof problem has only the second part: there is no algorithm to
write and no input, and the measured reduction is the kernel's check of your
proof.

The trusted statement is `Statement` in
[`Spec.lean`](../../evaluation/problems/birthday/Spec.lean). It uses Lean with
the pinned libraries VCVio and Mathlib v4.33.1.

## The Lean Statement

Both halves are copied verbatim from existing libraries (see
[Source of the Statement](#source-of-the-statement)). With docstrings omitted:

```lean
import VCVio.OracleComp.QueryTracking.Collision
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace Cslib.Probability.PMF

variable {α β : Type*}

noncomputable def iid (μ : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => do
      let a ← μ
      (iid μ k).map (Fin.cons a)

end Cslib.Probability.PMF

section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

def BirthdayUpperBound : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι} [IsUniformSpec spec] {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ),
    IsTotalQueryBound oa n →
    (∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) →
    Pr[fun z => CacheHasCollision z.2 | (simulateQ cachingOracle oa).run ∅] ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card (spec.Range default))

end

open Cslib.Probability.PMF in
def BirthdayLowerBound.{u} : Prop :=
  ∀ {α : Type u} [Fintype α] (μ : PMF α) (k : ℕ),
    ((iid μ k).toOuterMeasure {x | Function.Injective x}).toReal ≤
      (Fintype.card α).descFactorial k / (Fintype.card α : ℝ) ^ k

def Statement.{u} : Prop := BirthdayUpperBound ∧ BirthdayLowerBound.{u}
```

**Upper bound.** The vocabulary is VCVio's; the definitions are imported, not
copied.

- `spec : OracleSpec ι` is a family of oracles: `ι` is the set of oracle
  inputs, and an input `t` is answered in the type `spec.Range t`.
  `IsUniformSpec spec` says that every answer type is finite and nonempty and
  that a fresh answer is uniform on it.
- `oa : OracleComp spec α` is an algorithm that queries the oracle and returns
  a value in `α`. Each query may depend on the earlier answers, so `oa` is
  adaptive. `IsTotalQueryBound oa n` says that `oa` makes at most `n` queries
  on every path, repeated queries included.
- `cachingOracle` is the lazily sampled random oracle: it answers a repeated
  input from its cache and otherwise samples a fresh uniform answer and stores
  it. `(simulateQ cachingOracle oa).run ∅` runs `oa` against it from the empty
  cache and returns the result of `oa` together with the final cache, `z.2`.
- `CacheHasCollision cache` says that two distinct inputs have the same cached
  answer.
- `Pr[p | mx]` is the probability that the output of `mx` satisfies `p`, a
  value in `ℝ≥0∞`.

`spec.Range default` is the answer type of a fixed input, and the second
hypothesis says that it is the smallest answer type; write `N` for its size.
The conclusion is `Pr[collision] ≤ n(n − 1) / 2N`. The product `n * (n - 1)`
is computed in `ℕ`, so it is `0` for `n = 0`.

**Lower bound.** `PMF α` is Mathlib's type of probability distributions on
`α`. `iid μ k` is the distribution of `k` independent samples of `μ`, as a
tuple `Fin k → α`; the samples are distinct exactly when the tuple is
injective. `Nat.descFactorial N k` is the falling factorial
`N(N − 1)⋯(N − k + 1)`. The conclusion is a real inequality:
`Pr[the k samples are distinct] ≤ N(N − 1)⋯(N − k + 1) / N^k`, where
`N = Fintype.card α`. For `k > N` the right-hand side is `0`: more samples
than elements always collide.

The two halves use two models. In the uniform case they describe the same
experiment: `q` distinct queries to a random oracle with a single answer set
return `q` independent uniform samples.

## Source of the Statement

| Half | Library | File | Name |
| --- | --- | --- | --- |
| Upper bound | VCVio | `VCVio/OracleComp/QueryTracking/Birthday.lean` | `OracleComp.probEvent_cacheCollision_le_birthday_total_tight` |
| Lower bound | cslib-frontier | `CslibFrontier/Probability/IID/Birthday.lean` | `Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow` |
| Definition `iid` | cslib-frontier | `CslibFrontier/Probability/IID.lean` | `Cslib.Probability.PMF.iid` |

The upper bound is from [VCVio](https://github.com/Verified-zkEVM/VCV-io) at
commit `dc39dbd816a96ca78f935a1ec63b36fdc3707075`, the last commit on Lean
4.33.1; later versions name the theorem
`OracleComp.prEvent_cacheCollision_le_birthday_total_tight`. VCVio at that
commit is a pinned dependency of this problem, and its definitions are used
directly. The lower bound and `iid` are from
[cslib-frontier](https://github.com/cslib-community/cslib-frontier) at commit
`af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`. cslib-frontier needs a newer Lean
and is not a dependency; `iid` is copied character for character and uses only
Mathlib's `PMF`.

Each theorem's hypotheses and conclusion are copied unchanged, character for
character. The differences are in the wrapping:

- Each statement here is a definition of type `Prop` (`BirthdayUpperBound`,
  `BirthdayLowerBound`) with its own docstring and no proof, so the theorem's
  binders become `∀` and `→`.
- The section variables that the theorems use are written out: `ι`, `spec` and
  their instances for VCVio; `{α : Type*}` for cslib-frontier, here
  `{α : Type u}` with the universe named. The VCVio file also declares a
  section variable `[spec.DecidableEq]` and removes it from this theorem with
  `omit [spec.DecidableEq] in`, so it does not appear.
- The libraries' module headers and namespaces are replaced by plain imports
  and `open` lines; VCVio's two `open` lines are kept.
- `Statement` is the conjunction of the two.

The theorem names in the tables of this page are those at the commits named
here.

Related results:

| Library | File | Theorem | What it states |
| --- | --- | --- | --- |
| VCVio | `VCVio/OracleComp/QueryTracking/Birthday.lean` | `OracleComp.probEvent_logCollision_le_birthday_total_tight` (later `prEvent_…`) | The same upper bound for collisions in the query log |
| cslib-frontier | `CslibFrontier/Probability/UniformEmbedding.lean` | `Cslib.Probability.prob_not_injective_uniform_le` | The upper bound `k(k − 1) / 2N` for a uniform function on a `k`-element type |
| cslib-frontier | `CslibFrontier/Probability/IID/Distinct.lean` | `Cslib.Probability.PMF.iid_not_injective_le` | Upper bound for independent samples of any law: the expected number of colliding pairs |
| cslib-frontier | `CslibFrontier/Probability/IID/Birthday.lean` | `Cslib.Probability.PMF.iid_uniformOfFintype_injective` | Equality in the lower bound for the uniform distribution |
| cslib-frontier | same file | `Cslib.Probability.PMF.one_sub_exp_neg_le_iid_not_injective` | The consequence `1 − e^(−k(k − 1) / 2N) ≤ Pr[collision]` (Boneh–Shoup, Theorem B.1(i), Corollary B.2) |
| cslib-frontier | same file | `Cslib.Probability.PMF.min_le_iid_not_injective` | The consequence `min(k(k − 1) / 4N, 0.63) ≤ Pr[collision]` (Boneh–Shoup, Corollary B.2) |
| Tau Ceti | `TauCeti/Probability/UniformSampling.lean` | `TauCeti.Probability.uniformOn_not_injective_apply_eq`, `uniformOn_not_injective_le` | Exact probability and upper bound for uniform functions on a finite set |
| Mathlib Archive | `Archive/Wiedijk100Theorems/BirthdayProblem.lean` | `Theorems100.birthday` | The count for 23 people and 365 days |

We found no general birthday bound in Mathlib itself or in CSLib.

## Constraints and Scoring

There are no test cases. The judge replays the complete closure of `main`, plus a
small fixed set of core declarations that the checker always includes, three
times, and the score `P` is the median instruction count, lowest first. Every
declaration in the closure counts, including the Mathlib and VCVio lemmas and
tactic-generated helpers a proof uses; the closure of `Statement` and the fixed
set form a floor that every submission shares.

| Check | Limit |
| --- | ---: |
| Watchdog per replay | <!-- c:judge.correctness_replay_timeout_seconds s -->300 s<!-- /c --> |

Memory: **<!-- c:problems.birthday.memory_mb mib_gib -->4096 MiB (4 GiB)<!-- /c -->**. The [shared scoring rules](README.md#scoring)
and [resource limits](../evaluation.md#evaluation-process) apply.

## Submission Requirements

Submit one `Submission.lean` with this declaration inside `namespace Submission`:

```text
main : Statement
```

Prove `Statement` exactly as given in `Spec.lean`; there is no `impl` to write.
You may use the import closure of the two modules that `Spec.lean` imports,
from the pinned VCVio and Mathlib, and no imports outside it. That closure does
not contain VCVio's `Birthday.lean`, so the library theorem cannot be cited;
the proof has to be in your file. The
[shared submission requirements](README.md#submission) apply.

## Starter Code and Local Testing

The [starter](../../problems/birthday/Submission.lean) is `theorem main : Statement := sorry`.
The [complete example](../../examples/birthday/Submission.lean) proves both
halves; they are the two library proofs, ported to this problem's imports.

- **Upper bound** (VCVio's proof). Induction on the computation, for an
  arbitrary collision-free starting cache with at most `k` entries: a query
  that hits the cache changes nothing; a query that misses draws a uniform
  answer, and at most `k` of the possible answers collide with an existing
  entry, so the step creates a collision with probability at most `k / N`.
  Summing over at most `n` queries from the empty cache gives
  `(0 + 1 + ⋯ + (n − 1)) / N = n(n − 1) / 2N`.
- **Lower bound** (cslib-frontier's proof).
  The probability that `k` samples of `μ` are distinct is the sum, over
  injective `k`-tuples, of the product of the point probabilities. By a weak
  form of Maclaurin's inequality, proved by adding one point of the set at a
  time with Bernoulli's inequality, this is at most its value for equal point
  probabilities, `N(N − 1)⋯(N − k + 1) / N^k`.

A practical point: with VCVio imported, the tactic `classical` can time out
when it has to supply `DecidableEq α` for a type variable (the example meets
this once, in `iid_injective_le_descFactorial_div_pow`). Naming the instance
avoids it: `have : DecidableEq α := Classical.decEq α`.

Install Git, Python 3.9+, and `elan`, then run from the repository root:

```bash
cd problems/birthday
python3 setup.py
lake build
```

Setup prepares the pinned dependencies and initially needs network access; it
downloads the complete Mathlib cache. The first `lake build` compiles the VCVio
modules that `Spec.lean` imports, which takes a few minutes.
Edit only `Submission.lean`. Warnings are errors in the participant package, so
the starter's `sorry` fails `lake build` until the proof is complete.
`lake build` checks the proof, not official acceptance or score. See the
[participant guide](../../problems/birthday/README.md) and
[optional kernel evaluation](../../evaluation/README.md).
