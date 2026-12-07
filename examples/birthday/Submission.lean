import Spec

/-!
# Lean Kernel Challenge problem `birthday` — complete example

A complete proof of `Statement` (see `Spec.lean`), in two parts.

* Part 1 proves `BirthdayUpperBound`: an oracle computation that makes at most `n` queries leaves
  a collision in the cache of the lazily sampled random oracle with probability at most
  `n * (n - 1) / (2 N)`. The proof is VCVio's, copied without change.
* Part 2 proves `BirthdayLowerBound`: `k` independent samples of any law on a type with `N`
  elements are distinct with probability at most `N (N - 1) ⋯ (N - k + 1) / N ^ k`, the value for
  the uniform law. The proof is cslib-frontier's, ported to this problem's Lean and Mathlib.

`main`, at the end, puts the two together. Each part starts with a comment that names its source,
lists every change made to it, and outlines the argument. Both sources are released under the
Apache 2.0 license.
-/

/-!
## Part 1. Upper bound: cache collisions of a lazily sampled random oracle

This part proves `BirthdayUpperBound` from `Spec.lean`: for an oracle computation that makes at
most `n` queries in total, the cache of the lazily sampled random oracle (`cachingOracle`, started
from the empty cache) contains a collision with probability at most
`n * (n - 1) / (2 * |Range default|)`.

### Source

The proof is copied from VCVio (https://github.com/Verified-zkEVM/VCV-io), commit
`dc39dbd816a96ca78f935a1ec63b36fdc3707075`, released under the Apache 2.0 license. It comes from
the file `VCVio/OracleComp/QueryTracking/Birthday.lean` (file author: James Waters), which
provides

* `OracleComp.card_responses_creating_cacheCollision_le`,
* `OracleComp.run_simulateQ_cachingOracle_query_bind_of_hit` (private in the source),
* `OracleComp.run_simulateQ_cachingOracle_query_bind_of_miss` (private in the source),
* `OracleComp.probEvent_cacheCollision_run_le_sum_aux` (private in the source),
* `OracleComp.probEvent_cacheCollision_le_birthday_total_tight`, the theorem itself.

`Birthday.lean` is not among the modules that `Spec.lean` imports, so these five declarations are
copied here. The proof also uses the Gauss sum `ENNReal.gauss_sum_inv_eq` from VCVio's
`ToMathlib/Data/ENNReal/Gauss.lean`. That module is imported by `Spec.lean` through other
modules, so the lemma is used directly and is not copied.

### Changes from the source

* The source file is a Lean module. Its `module` line, its `public import` lines and
  `@[expose] public section` are removed; this file is not a module, and its only import is
  `Spec`.
* The declarations are in the namespace `Submission.OracleComp` instead of `OracleComp`. The
  `open` lines of `Birthday.lean` are placed inside `namespace Submission`.
* Only the five declarations listed above are copied. The log-collision theorems of
  `Birthday.lean` and its loose and per-index corollaries of the cache bound are not needed and
  are left out.
* `Submission.upper` is added at the end. It restates
  `probEvent_cacheCollision_le_birthday_total_tight` as `BirthdayUpperBound`.

The statements, the doc comments and the proof text of the copied declarations are unchanged. The
section variables and the `omit` lines are also those of the source.

### Outline of the argument

The main lemma, `probEvent_cacheCollision_run_le_sum_aux`, is proved by induction on the
computation and is stated for an arbitrary starting cache: if the cache has no collision and its
populated keys lie in a set of at most `k` elements, then a computation that makes at most `m`
queries ends with a collision in the cache with probability at most
`∑ j ∈ range m, (k + j) / |Range default|`. A query whose answer is already in the cache samples
nothing and leaves the cache unchanged, so the induction hypothesis applies directly with one
query fewer. A query that misses the cache draws a uniform answer, and by
`card_responses_creating_cacheCollision_le` at most `k` answers collide with an existing entry,
because distinct colliding answers must collide with distinct populated keys; so this step creates
a collision with probability at most `k / |Range t| ≤ k / |Range default|`. If it creates none,
the computation continues from a collision-free cache with at most `k + 1` populated keys, and
`probEvent_bind_le_add` adds the two contributions. Starting from the empty cache (`k = 0`) the
bound is `∑ j ∈ range n, j / |Range default|`, which `ENNReal.gauss_sum_inv_eq` evaluates to
`n * (n - 1) / (2 * |Range default|)`.
-/

namespace Submission

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [spec.DecidableEq] [IsUniformSpec spec]

open Classical in
omit [spec.DecidableEq] [IsUniformSpec spec] in
/-- At a fresh query, the number of responses that would create a cache collision is at most
the number of keys known to be populated in the current collision-free cache.

The finite set `S` need only cover the populated keys; it may be a convenient external bound
rather than the cache's exact support. This form is intended for adaptive birthday arguments,
where `S` grows by one after each cache miss. -/
theorem card_responses_creating_cacheCollision_le [spec.Fintype]
    {cache₀ : QueryCache spec} {t : spec.Domain}
    {S : Finset spec.Domain} (hnocoll : ¬CacheHasCollision cache₀)
    (hSmem : ∀ t', cache₀ t' ≠ none → t' ∈ S) :
    (Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card ≤ S.card := by
  have hmust : ∀ u, CacheHasCollision (cache₀.cacheQuery t u) →
      ∃ t' : spec.Domain, t' ≠ t ∧ ∃ v : spec.Range t', cache₀ t' = some v ∧ HEq u v := by
    intro u ⟨t₁, t₂, u₁, u₂, hne, h1, h2, hequ⟩
    by_cases ht1 : t₁ = t
    · subst ht1
      refine ⟨t₂, hne.symm, u₂, by rwa [QueryCache.cacheQuery_of_ne _ _ hne.symm] at h2, ?_⟩
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at h1
      subst h1; exact hequ
    · by_cases ht2 : t₂ = t
      · subst ht2
        refine ⟨t₁, hne, u₁, by rwa [QueryCache.cacheQuery_of_ne _ _ ht1] at h1, ?_⟩
        simp only [QueryCache.cacheQuery_self, Option.some.injEq] at h2
        subst h2; exact hequ.symm
      · exact absurd ⟨t₁, t₂, u₁, u₂, hne, by rwa [QueryCache.cacheQuery_of_ne _ _ ht1] at h1,
          by rwa [QueryCache.cacheQuery_of_ne _ _ ht2] at h2, hequ⟩ hnocoll
  let f : spec.Range t → spec.Domain := fun u =>
    if h : CacheHasCollision (cache₀.cacheQuery t u) then (hmust u h).choose else t
  refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hfeq => ?_)
  · have hu' := (Finset.mem_filter.mp hu).2
    obtain ⟨_, v, hcache, _⟩ := (hmust u hu').choose_spec
    rw [show f u = _ from dif_pos hu']
    exact hSmem _ (hcache ▸ Option.some_ne_none v)
  · have hu₁' := (Finset.mem_filter.mp hu₁).2
    have hu₂' := (Finset.mem_filter.mp hu₂).2
    rw [show f u₁ = _ from dif_pos hu₁', show f u₂ = _ from dif_pos hu₂'] at hfeq
    obtain ⟨_, v₁, hcache₁, heq₁⟩ := (hmust u₁ hu₁').choose_spec
    obtain ⟨_, v₂, hcache₂, heq₂⟩ := (hmust u₂ hu₂').choose_spec
    suffices aux : ∀ (a b : spec.Domain) (va : spec.Range a) (vb : spec.Range b),
        cache₀ a = some va → cache₀ b = some vb → a = b → HEq va vb from
      eq_of_heq (heq₁.trans ((aux _ _ _ _ hcache₁ hcache₂ hfeq).trans heq₂.symm))
    intro a b va vb ha hb hab
    subst hab; rw [ha] at hb; exact heq_of_eq (Option.some.inj hb)

omit [spec.DecidableEq] [IsUniformSpec spec] in
private lemma run_simulateQ_cachingOracle_query_bind_of_hit {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec} {v : spec.Range t}
    (hv : cache₀ t = some v) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      (simulateQ cachingOracle (mx v)).run cache₀ := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  have hcache : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
      pure (v, cache₀) := by
    simp [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.run_bind, StateT.run_get, hv, pure_bind, StateT.run_pure]
  rw [hcache, pure_bind]
  simp [OracleQuery.cont_query]

omit [spec.DecidableEq] [IsUniformSpec spec] in
private lemma run_simulateQ_cachingOracle_query_bind_of_miss {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec}
    (ht_none : cache₀ t = none) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      liftM (query t) >>= fun u =>
        (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  have hstep : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
      (liftM (query t) >>= fun u => pure (u, cache₀.cacheQuery t u) : OracleComp spec _) := by
    simp only [cachingOracle.apply_eq, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.run_bind, StateT.run_get, pure_bind, ht_none]
    change (StateT.lift (PFunctor.FreeM.lift (P := spec.toPFunctor) t) cache₀ >>= _) = _
    simp only [StateT.lift, monad_norm, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run]; rfl
  rw [hstep]; simp [monad_norm]

omit [spec.DecidableEq] in
/-- **Cache-collision induction core**: running any computation `ob` (bounded by `m` queries)
through `cachingOracle` starting from a collision-free cache `cache₀` whose populated keys fit
in a set of size at most `k` produces a collision with probability at most
`∑ j ∈ range m, (k + j) / |Range default|`.

Generalizing over the starting cache and its key budget `k` lets the bound thread through each
fresh query: a cache miss enlarges the support set by one and shifts the per-step factor from
`k` to `k + 1`. The `hrange` hypothesis ensures `|Range default|` is minimal across oracle
indices, so the uniform per-query bound `1/|Range t|` is dominated by `1/|Range default|`.
This is the inductive engine behind `probEvent_cacheCollision_le_birthday_total_tight`. -/
private lemma probEvent_cacheCollision_run_le_sum_aux [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    {β : Type} (ob : OracleComp spec β) (m k : ℕ)
    (hm : IsTotalQueryBound ob m)
    (cache₀ : QueryCache spec)
    (hnocoll : ¬CacheHasCollision cache₀)
    (hbnd : ∃ S : Finset spec.Domain, S.card ≤ k ∧ ∀ t, cache₀ t ≠ none → t ∈ S) :
    Pr[fun z => CacheHasCollision z.2 | (simulateQ cachingOracle ob).run cache₀] ≤
      ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  let C := (Fintype.card (spec.Range default) : ℝ≥0∞)
  induction ob using OracleComp.inductionOn generalizing m k cache₀ with
  | pure x =>
    rw [simulateQ_pure]
    refine le_of_eq_of_le (probEvent_eq_zero fun z hz h => ?_) zero_le
    change z ∈ support (pure (x, cache₀) : OracleComp _ _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hnocoll h
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hm
    obtain ⟨hpos, hrest⟩ := hm
    by_cases ht : ∃ v, cache₀ t = some v
    · obtain ⟨v, hv⟩ := ht
      rw [run_simulateQ_cachingOracle_query_bind_of_hit hv]
      calc Pr[fun z => CacheHasCollision z.2 | (simulateQ cachingOracle (mx v)).run cache₀]
          ≤ ∑ j ∈ range (m - 1), ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            ih v (m - 1) k (hrest v) cache₀ hnocoll hbnd
        _ ≤ ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le m 1))
    · push Not at ht
      have ht_none : cache₀ t = none := Option.eq_none_iff_forall_ne_some.mpr ht
      rw [run_simulateQ_cachingOracle_query_bind_of_miss ht_none]
      have hε₁ : Pr[fun u => CacheHasCollision (cache₀.cacheQuery t u) |
          (spec.query t : OracleComp spec _)] ≤ (k : ℝ≥0∞) * C⁻¹ := by
        classical
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        rw [probEvent_query]
        have hbad_le_k :=
          (card_responses_creating_cacheCollision_le (t := t) hnocoll hSmem).trans hScard
        calc (↑(Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card :
                ℝ≥0∞) / ↑(Fintype.card (spec.Range t))
            ≤ (k : ℝ≥0∞) / ↑(Fintype.card (spec.Range t)) :=
              ENNReal.div_le_div_right (by exact_mod_cast hbad_le_k) _
          _ ≤ (k : ℝ≥0∞) * C⁻¹ := by
              rw [ENNReal.div_eq_inv_mul, mul_comm]
              gcongr
              change (Fintype.card (spec.Range default) : ℝ≥0∞) ≤ ↑(Fintype.card (spec.Range t))
              exact_mod_cast hrange t
      have hε₂ : ∀ u ∈ support (spec.query t : OracleComp spec _),
          ¬CacheHasCollision (cache₀.cacheQuery t u) →
          Pr[fun z => CacheHasCollision z.2 |
            (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)] ≤
              ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
        intro u _ hnocoll'
        apply ih u (m - 1) (k + 1) (hrest u) _ hnocoll'
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        exact ⟨insert t S,
          le_trans (Finset.card_insert_le t S) (by lia),
          fun t' ht' => by
            by_cases heq : t' = t
            · exact heq ▸ Finset.mem_insert_self _ S
            · rw [QueryCache.cacheQuery_of_ne cache₀ _ heq] at ht'
              exact Finset.mem_insert_of_mem (hSmem t' ht')⟩
      have hcombine := probEvent_bind_le_add
        (mx := (spec.query t : OracleComp spec _))
        (my := fun u => (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u))
        (p := fun u => ¬CacheHasCollision (cache₀.cacheQuery t u))
        (q := fun z => ¬CacheHasCollision z.2)
        (ε₁ := (k : ℝ≥0∞) * C⁻¹)
        (ε₂ := ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹)
        (by simpa [not_not] using hε₁)
        (by simpa [not_not] using hε₂)
      simp only [not_not] at hcombine
      calc Pr[fun z => CacheHasCollision z.2 |
              liftM (query t) >>= fun u =>
                (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)]
          ≤ (k : ℝ≥0∞) * C⁻¹ + ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            hcombine
        _ = ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
            conv_rhs => rw [show m = (m - 1) + 1 from by lia]
            rw [Finset.sum_range_succ' (fun j => ((k + j : ℕ) : ℝ≥0∞) * C⁻¹)]
            simp only [Nat.add_zero]
            rw [add_comm, Finset.sum_congr rfl fun j _ => by
              rw [show k + 1 + j = k + (j + 1) from by lia]]

omit [spec.DecidableEq] in
/-- **Tight birthday bound for `cachingOracle`** (total query bound):
The probability of a collision in the cache is ≤ n*(n-1)/(2|C|). -/
theorem probEvent_cacheCollision_le_birthday_total_tight {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr[fun z => CacheHasCollision z.2 | (simulateQ cachingOracle oa).run ∅] ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  let C := (Fintype.card (spec.Range default) : ℝ≥0∞)
  calc Pr[fun z => CacheHasCollision z.2 | (simulateQ cachingOracle oa).run ∅]
      ≤ ∑ j ∈ range n, ((0 + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
        probEvent_cacheCollision_run_le_sum_aux hrange oa n 0 hbound ∅
          (by intro ⟨t₁, _, _, _, _, h1, _, _⟩; simp at h1)
          ⟨∅, by simp, fun t ht => absurd (by simp : (∅ : QueryCache spec) t = none) ht⟩
    _ = ∑ j ∈ range n, (j : ℝ≥0∞) * C⁻¹ := by simp
    _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * C) := ENNReal.gauss_sum_inv_eq n C

end OracleComp

theorem upper : BirthdayUpperBound :=
  fun oa n hbound hrange =>
    OracleComp.probEvent_cacheCollision_le_birthday_total_tight oa n hbound hrange

end Submission

/-!
## Part 2. Lower bound: independent samples of any law

This part proves `BirthdayLowerBound` from `Spec.lean`: for every law `μ` on a finite type `α` with
`n = Fintype.card α` elements and every `k`, `k` independent samples of `μ` are distinct with
probability at most `(n)_k / n ^ k`, where `(n)_k = n (n - 1) ⋯ (n - k + 1)`. This is the
probability for the uniform law, so two samples are equal with probability at least
`1 - (n)_k / n ^ k`, with equality for the uniform law. The bound `1 - exp (-k (k - 1) / (2 n))` of
D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Appendix B.1,
Theorem B.1(i) and Corollary B.2, follows from it and is not proved here.

### Source

The proof is ported from cslib-frontier, <https://github.com/cslib-community/cslib-frontier>,
commit `af09e9e44fcdbc0caa9bcfd7ca94190cc29187a2`, released under the Apache 2.0 license, author
Samuel Schlesinger. The theorem is `Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow`.
The declarations below come from these files of `CslibFrontier/`, and each keeps its name and its
statement:

* `Foundations/Analysis/BernoulliInequality.lean`: `Real.pow_add_mul_sub_le_pow`;
* `Probability/PMF.lean`: `tsum_toReal`, `sum_toReal`;
* `Probability/PMF/Event.lean`: `toOuterMeasure_apply_toReal`;
* `Probability/IID.lean`: `piFin`, `piFin_const`, `piFin_apply`, `iid_apply`;
* `Probability/IID/Birthday.lean`: `distinctMass`, `distinctMass_zero`, `distinctMass_succ`,
  `distinctMass_insert`, `cast_sub_mul_descFactorial`, `distinctMass_le_step`, `distinctMass_le`,
  `sum_injective_eq_distinctMass`, `iid_injective_toReal`,
  `iid_injective_le_descFactorial_div_pow`.

The headers of the two `Probability/PMF` files also name Josha Dekker, Devon Tuma, Kexing Ying and
Renfei Zhou as authors.

### Changes made in the port

The source is written for Lean 4.37.0-rc1 with the module system; this file is for Lean 4.33.1
and Mathlib v4.33.1, and is not a module.

* The module keywords (`module`, `public import`, `@[expose] public section`, `private`) are
  dropped, and the only import is `Spec`.
* Everything is in the namespace `Submission`. The lemma from the source namespace `Real` is in
  `Submission.Real`, and the lemmas from `Cslib.Probability.PMF` are in `Submission` itself. `Cslib.Probability.PMF.iid` is the
  definition in `Spec.lean`, which is a copy of the library's.
* Only what the bound `(n)_k / n ^ k` needs is ported. The exponential bounds
  `1 - exp (-k (k - 1) / (2 n))` and `min (k (k - 1) / (4 n)) 0.63` that the library derives from
  it, the value of the probability for the uniform law and the upper bounds are left out, and one
  doc comment loses its reference to a lemma that is left out.
* Lemma names that differ in this Mathlib are replaced: `ENNReal.tsum_eq_zero` for
  `tsum_eq_zero_iff`, and `if_neg` for `ite_eq_right`.
* `sum_injective_eq_distinctMass` has one more line, which unfolds `Fin.consEquiv`: in this Mathlib
  `simp` rewrites `Fin.consEquiv α (a, w) i` to `Fin.cons a w i`, but not `Fin.consEquiv α (a, w)`
  to `Fin.cons a w`.
* `iid_injective_le_descFactorial_div_pow` names its instance `Classical.decEq α` where the source
  has the tactic `classical`. With the imports of `Spec`, `classical` does not give `DecidableEq α`
  here: the instance `DecidableEq spec.Domain` of VCVio applies to every type, and the search runs
  out of heartbeats before it reaches `Classical.propDecidable`.

### Outline

* For nonnegative point weights `p` on a finite set `s`, `distinctMass p k s` is the total weight
  of the injective `k`-tuples with entries in `s`. It is at most
  `(|s|)_k ((∑ a ∈ s, p a) / |s|) ^ k`, its value for equal weights (`distinctMass_le`, a weak form
  of Maclaurin's inequality). The proof adds one point of `s` at a time (`distinctMass_insert`),
  and the step (`distinctMass_le_step`) is the tangent-line form of Bernoulli's inequality,
  `y ^ (k + 1) + (k + 1) y ^ k (x - y) ≤ x ^ (k + 1)` (`Real.pow_add_mul_sub_le_pow`).
* The probability that the samples are distinct is `distinctMass` for the point masses of `μ` on
  the whole type (`iid_injective_toReal`), so for every law it is at most `(n)_k / n ^ k`
  (`iid_injective_le_descFactorial_div_pow`).
-/

namespace Submission

open Cslib.Probability.PMF (iid)

/-! ### Bernoulli's inequality

From `CslibFrontier/Foundations/Analysis/BernoulliInequality.lean`. -/

namespace Real

/-- The tangent-line inequality for `x ↦ x ^ (n + 1)` on `[0, ∞)`, a homogeneous form of
Bernoulli's inequality: `y ^ (n + 1) + (n + 1) y ^ n (x - y) ≤ x ^ (n + 1)` for `0 ≤ x` and
`0 ≤ y`. -/
theorem pow_add_mul_sub_le_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    y ^ (n + 1) + (n + 1) * y ^ n * (x - y) ≤ x ^ (n + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [zero_pow hn.ne', pow_nonneg hx]
  · have hb := one_add_mul_le_pow (a := x / y - 1) (by linarith [div_nonneg hx hy.le]) (n + 1)
    have hyn : 0 < y ^ (n + 1) := pow_pos hy _
    rw [show 1 + (x / y - 1) = x / y by ring, div_pow, le_div_iff₀ hyn] at hb
    push_cast at hb
    calc y ^ (n + 1) + (n + 1) * y ^ n * (x - y)
        = (1 + (n + 1) * (x / y - 1)) * y ^ (n + 1) := by
          field_simp
          ring
      _ ≤ x ^ (n + 1) := hb

end Real

/-! ### Real-valued probability masses

From `CslibFrontier/Probability/PMF.lean`. -/

section PMF

variable {α : Type*}

/-- The real-valued masses of any discrete distribution sum to one. -/
@[simp] theorem tsum_toReal (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- The real-valued probabilities of a finite distribution sum to one. -/
theorem sum_toReal [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by simpa using tsum_toReal p

end PMF

/-! ### Event probabilities of discrete distributions

From `CslibFrontier/Probability/PMF/Event.lean`. -/

section Event

variable {α : Type*}

open Classical in
/-- Event probabilities on finite spaces are sums of the masses of their members. -/
theorem toOuterMeasure_apply_toReal [Fintype α] (p : PMF α) (event : Set α) :
    (p.toOuterMeasure event).toReal = ∑ a, if a ∈ event then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ event <;> simp [ha]
  · intro a _
    by_cases ha : a ∈ event <;> simp [ha, PMF.apply_ne_top]

end Event

/-! ### Independent draws from a distribution

From `CslibFrontier/Probability/IID.lean`. The definition `iid` is in `Spec.lean`. -/

section IID

variable {α : Type*}

/-- Independent draws from a `Fin k`-indexed family of distributions, as a tuple: draw the first
coordinate, then the others. -/
noncomputable def piFin : {k : ℕ} → (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p => (p 0).bind fun a => (piFin fun j => p j.succ).map (Fin.cons a)

/-- Independent draws from a constant family are `iid`. -/
theorem piFin_const (μ : PMF α) : ∀ k : ℕ, piFin (fun _ : Fin k => μ) = iid μ k
  | 0 => rfl
  | k + 1 => by
    simp only [piFin, iid, piFin_const μ k]
    rfl

/-- A tuple of independent draws has the product of the masses of its coordinates. -/
@[simp] theorem piFin_apply :
    ∀ {k : ℕ} (p : Fin k → PMF α) (v : Fin k → α), piFin p v = ∏ i, p i (v i)
  | 0, p, v => by
    rw [piFin, Fin.prod_univ_zero, Subsingleton.elim v Fin.elim0, PMF.pure_apply_self]
  | k + 1, p, v => by
    rw [piFin, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (v 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail v), piFin_apply (fun j => p j.succ) (Fin.tail v)]
      · simp [Fin.cons_self_tail, Fin.tail]
      · intro w hw
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (by rw [h, Fin.tail_cons]) hw
    · intro a ha
      rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
      intro w
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (by rw [h, Fin.cons_zero]) ha

/-- A tuple of independent draws has the product of the masses of its coordinates. -/
@[simp] theorem iid_apply (μ : PMF α) {k : ℕ} (v : Fin k → α) : iid μ k v = ∏ i, μ (v i) := by
  rw [← piFin_const, piFin_apply]

end IID

/-! ### Mass of injective tuples

From `CslibFrontier/Probability/IID/Birthday.lean`, as is the rest of the file. -/

section DistinctMass

variable {α : Type*} [DecidableEq α]

/-- Total weight of the injective `k`-tuples with entries in `s`, for point weights `p`. -/
def distinctMass (p : α → ℝ) : ℕ → Finset α → ℝ
  | 0, _ => 1
  | k + 1, s => ∑ a ∈ s, p a * distinctMass p k (s.erase a)

@[simp] theorem distinctMass_zero (p : α → ℝ) (s : Finset α) :
    distinctMass p 0 s = 1 := rfl

theorem distinctMass_succ (p : α → ℝ) (k : ℕ) (s : Finset α) :
    distinctMass p (k + 1) s = ∑ a ∈ s, p a * distinctMass p k (s.erase a) := rfl

/-- Adding a point `x` to `s` adds the tuples that use `x` in one of their `k + 1` places. -/
theorem distinctMass_insert (p : α → ℝ) : ∀ (k : ℕ) (s : Finset α) (x : α), x ∉ s →
    distinctMass p (k + 1) (insert x s) =
      distinctMass p (k + 1) s + (k + 1) * (p x * distinctMass p k s)
  | 0, s, x, hx => by simp [distinctMass_succ, hx, add_comm]
  | k + 1, s, x, hx => by
    have key (a) (ha : a ∈ s) : p a * distinctMass p (k + 1) ((insert x s).erase a) =
        p a * distinctMass p (k + 1) (s.erase a) +
          (k + 1) * (p x * (p a * distinctMass p k (s.erase a))) := by
      rw [Finset.erase_insert_of_ne (fun h : x = a => hx (h ▸ ha)),
        distinctMass_insert p k (s.erase a) x (hx ∘ Finset.mem_of_mem_erase)]
      ring
    rw [distinctMass_succ p (k + 1) (insert x s), Finset.sum_insert hx, Finset.erase_insert hx,
      Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← distinctMass_succ, ← distinctMass_succ]
    push_cast; ring

theorem cast_sub_mul_descFactorial (m k : ℕ) :
    ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ) = ((m : ℝ) - k) * m.descFactorial k := by
  rcases le_or_gt k m with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

/-- The inductive step of `distinctMass_le`: the bounds for a set of `m` points with total weight
`S` give the bound after adding a point of weight `px`. -/
theorem distinctMass_le_step (k m : ℕ) {S px A B : ℝ} (hS : 0 ≤ S) (hpx : 0 ≤ px)
    (hS0 : m = 0 → S = 0) (hA : A ≤ (m.descFactorial (k + 1) : ℝ) * (S / m) ^ (k + 1))
    (hB : B ≤ (m.descFactorial k : ℝ) * (S / m) ^ k) :
    A + (k + 1) * (px * B) ≤
      ((m + 1).descFactorial (k + 1) : ℝ) * ((px + S) / ((m + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  have ht0 : 0 ≤ S / m := div_nonneg hS (Nat.cast_nonneg m)
  have hmt : (m : ℝ) * (S / m) = S := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [hS0 rfl]
    · exact mul_div_cancel₀ S (Nat.cast_ne_zero.2 h0.ne')
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hu0 : 0 ≤ (px + S) / ((m + 1 : ℕ) : ℝ) := div_nonneg (add_nonneg hpx hS) hm1.le
  have hpxu : px = ((m + 1 : ℕ) : ℝ) * ((px + S) / ((m + 1 : ℕ) : ℝ)) - m * (S / m) := by
    rw [hmt, mul_div_cancel₀ _ hm1.ne']; ring
  generalize S / (m : ℝ) = t at *
  generalize (px + S) / ((m + 1 : ℕ) : ℝ) = u at *
  rw [Nat.descFactorial_succ, Nat.cast_mul, cast_sub_mul_descFactorial] at hA
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
  calc A + (k + 1) * (px * B)
      ≤ ((m : ℝ) - k) * m.descFactorial k * t ^ (k + 1) +
          (k + 1) * (px * (m.descFactorial k * t ^ k)) := add_le_add hA (by gcongr)
    _ = ((m + 1 : ℕ) : ℝ) * m.descFactorial k * (t ^ (k + 1) + (k + 1) * t ^ k * (u - t)) := by
        rw [hpxu]; push_cast; ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * m.descFactorial k * u ^ (k + 1) := by
        gcongr; exact Real.pow_add_mul_sub_le_pow hu0 ht0 k

/-- Among nonnegative weights on `s` with a given sum, equal weights maximize the mass of injective
`k`-tuples: a weak form of Maclaurin's inequality. -/
theorem distinctMass_le (p : α → ℝ) (s : Finset α) (hp : ∀ a ∈ s, 0 ≤ p a) (k : ℕ) :
    distinctMass p k s ≤ (s.card.descFactorial k : ℝ) * ((∑ a ∈ s, p a) / s.card) ^ k := by
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [distinctMass_succ]
  | insert x s hx ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hps : ∀ a ∈ s, 0 ≤ p a := fun a ha => hp a (Finset.mem_insert_of_mem ha)
      rw [distinctMass_insert p k s x hx, Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
      exact distinctMass_le_step k s.card (Finset.sum_nonneg hps)
        (hp x (Finset.mem_insert_self x s))
        (fun h => by simp [Finset.card_eq_zero.1 h]) (ih hps (k + 1)) (ih hps k)

/-- `distinctMass p k s` is the sum of `∏ i, p (v i)` over the injective `v : Fin k → α` with values
in `s`. -/
theorem sum_injective_eq_distinctMass [Fintype α] (p : α → ℝ) :
    ∀ (k : ℕ) (s : Finset α),
      (∑ v : Fin k → α, if Function.Injective v ∧ ∀ i, v i ∈ s then ∏ i, p (v i) else 0) =
        distinctMass p k s
  | 0, _ => by simp [Function.injective_of_subsingleton]
  | k + 1, s => by
    rw [distinctMass_succ, ← (Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (by rw [Finset.sum_ite_mem, Finset.univ_inter])
    split_ifs with ha
    · rw [← sum_injective_eq_distinctMass p k (s.erase a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hiff : (Function.Injective (Fin.cons a w : Fin (k + 1) → α) ∧
          ∀ i, (Fin.cons a w : Fin (k + 1) → α) i ∈ s) ↔
          (Function.Injective w ∧ ∀ i, w i ∈ s.erase a) := by
        simp only [Fin.cons_injective_iff, Set.mem_range, not_exists, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ, Finset.mem_erase, ha, true_and, forall_and]
        tauto
      by_cases h : Function.Injective w ∧ ∀ i, w i ∈ s.erase a <;>
        simp [hiff, h, Fin.prod_univ_succ]
    · exact Finset.sum_eq_zero fun w _ => if_neg fun ⟨_, h⟩ => ha (by simpa using h 0)

end DistinctMass

/-! ### Distinct samples and collisions -/

variable {α : Type*}

theorem iid_injective_toReal [Fintype α] [DecidableEq α] (μ : PMF α) (k : ℕ) :
    ((iid μ k).toOuterMeasure {x | Function.Injective x}).toReal =
      distinctMass (fun a => (μ a).toReal) k Finset.univ := by
  rw [toOuterMeasure_apply_toReal, ← sum_injective_eq_distinctMass]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [iid_apply, ENNReal.toReal_prod]

/-- For every law `μ` on a finite type with `n` elements, `k` independent samples are distinct with
probability at most `(n)_k / n ^ k`, which is the probability for the uniform law: the uniform law
maximizes the probability that the samples are distinct. -/
theorem iid_injective_le_descFactorial_div_pow [Fintype α] (μ : PMF α) (k : ℕ) :
    ((iid μ k).toOuterMeasure {x | Function.Injective x}).toReal ≤
      (Fintype.card α).descFactorial k / (Fintype.card α : ℝ) ^ k := by
  have : DecidableEq α := Classical.decEq α
  simpa only [iid_injective_toReal, sum_toReal, Finset.card_univ, div_eq_mul_inv, one_mul,
    inv_pow] using distinctMass_le (fun a => (μ a).toReal) Finset.univ
      (fun _ _ => ENNReal.toReal_nonneg) k

/-- The lower-bound half of problem `birthday`: `BirthdayLowerBound` is the statement of
`iid_injective_le_descFactorial_div_pow`. -/
theorem lower : BirthdayLowerBound := @iid_injective_le_descFactorial_div_pow

end Submission

namespace Submission

/-- The statement of problem `birthday`: the upper and the lower bound. -/
theorem main : Statement :=
  ⟨upper, lower⟩

end Submission
