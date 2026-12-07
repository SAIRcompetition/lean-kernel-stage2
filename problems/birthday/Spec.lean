import VCVio.OracleComp.QueryTracking.Collision
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Lean Kernel Challenge problem `birthday` — SPEC (trusted, locked)

The birthday bound, in both directions. Both statements are copied verbatim
from existing libraries: the hypotheses and the conclusion of each theorem are
unchanged. Each is written here as a definition of type `Prop`, so the
theorem's binders, with the section variables it uses, become `∀`/`→`, and the
library's namespace is replaced by `open` lines.

* **Upper bound** (`BirthdayUpperBound`). An oracle computation `oa` that makes
  at most `n` queries in total is run against a lazily sampled random oracle
  (`cachingOracle`, started from the empty cache). The final cache has a
  collision (two distinct inputs with equal answers) with probability at most
  `n (n - 1) / (2 N)`, where `N` is the size of the smallest answer type. The
  computation is arbitrary, so the bound covers adaptive queries.

  Source: VCVio (https://github.com/Verified-zkEVM/VCV-io), commit
  `dc39dbd816a96ca78f935a1ec63b36fdc3707075` (the last commit on Lean 4.33.1),
  theorem `OracleComp.probEvent_cacheCollision_le_birthday_total_tight` in
  `VCVio/OracleComp/QueryTracking/Birthday.lean` (Copyright (c) 2026 James
  Waters, released under the Apache 2.0 license). Later VCVio versions call it
  `OracleComp.prEvent_cacheCollision_le_birthday_total_tight`. The definitions
  it uses are imported from VCVio, not copied. The source file declares a
  section variable `[spec.DecidableEq]` and removes it from this theorem with
  `omit [spec.DecidableEq] in`; it is therefore absent here.

* **Lower bound** (`BirthdayLowerBound`). `k` independent samples of any law
  `μ` on a finite type with `N` elements are distinct with probability at most
  `N (N - 1) ⋯ (N - k + 1) / N ^ k`. So they contain two equal samples with
  probability at least `1 - N (N - 1) ⋯ (N - k + 1) / N ^ k`, which is the exact
  collision probability for the uniform law: the uniform law is the case of the
  birthday problem, and for other laws collisions are only more likely.

  Source: cslib-frontier (https://github.com/cslib-community/cslib-frontier),
  commit `af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, theorem
  `Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow` in
  `CslibFrontier/Probability/IID/Birthday.lean`, with the definition
  `Cslib.Probability.PMF.iid` from `CslibFrontier/Probability/IID.lean`, copied
  below (Copyright (c) 2026 Samuel Schlesinger, released under the Apache 2.0
  license). cslib-frontier is not a dependency: `iid` uses only Mathlib's `PMF`.

The lower bound is sharp, and it implies the usual closed forms. Since
`N (N - 1) ⋯ (N - k + 1) / N ^ k = ∏ i < k, (1 - i / N) ≤ exp (-k (k - 1) / (2 N))`,
the collision probability is at least `1 - exp (-k (k - 1) / (2 N))` (Boneh–Shoup,
Theorem B.1(i) and Corollary B.2), and for `k (k - 1) ≤ 2 N` at least
`(1 - 1/e) · k (k - 1) / (2 N)`, because `1 - exp (-x) ≥ (1 - 1/e) x` on `[0, 1]`.
These consequences are not part of the statement.
-/

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- `k` independent draws from `μ`, as a tuple: draw the first coordinate, then the others. -/
noncomputable def iid (μ : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => do
      let a ← μ
      (iid μ k).map (Fin.cons a)

end Cslib.Probability.PMF

section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

/-- **Birthday upper bound for a lazily sampled random oracle** (VCVio,
`OracleComp.probEvent_cacheCollision_le_birthday_total_tight`). If `oa` makes at most `n` queries
in total and `spec.Range default` is the smallest answer type, the cache left by running `oa`
with `cachingOracle` from the empty cache has a collision with probability at most
`n * (n - 1) / (2 * |spec.Range default|)`. -/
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
/-- **Birthday lower bound** (cslib-frontier,
`Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow`). For every law `μ` on a finite
type with `n` elements, `k` independent samples are distinct with probability at most
`(n)_k / n ^ k`, which is the probability for the uniform law. Equivalently, two samples are equal
with probability at least `1 - (n)_k / n ^ k`. -/
def BirthdayLowerBound.{u} : Prop :=
  ∀ {α : Type u} [Fintype α] (μ : PMF α) (k : ℕ),
    ((iid μ k).toOuterMeasure {x | Function.Injective x}).toReal ≤
      (Fintype.card α).descFactorial k / (Fintype.card α : ℝ) ^ k

/-- The fixed statement of this problem: both birthday bounds. -/
def Statement.{u} : Prop := BirthdayUpperBound ∧ BirthdayLowerBound.{u}
