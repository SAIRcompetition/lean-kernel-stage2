import Spec

open PowerSeries

namespace Submission

/-- `acc.reverse ++ zipWith (· - ·) as bs`; each difference is matched on, so it is stored
as a literal rather than as an unevaluated subtraction. -/
def subRev : List Int → List Int → List Int → List Int
  | acc, a :: as, b :: bs =>
    match a - b with
    | .ofNat v => subRev (.ofNat v :: acc) as bs
    | .negSucc v => subRev (.negSucc v :: acc) as bs
  | acc, _, _ => acc.reverse

/-- Multiply a truncated series by `1 - X^j`: `c_i = a_i - a_{i-j}`. -/
def mulOneSub (j : Nat) (l : List Int) : List Int :=
  subRev [] l (List.replicate j 0 ++ l)

/-- `r` passes of `mulOneSub j`, each result matched on (and so computed) before the next. -/
def pass (j : Nat) : Nat → List Int → List Int
  | 0, l => l
  | r + 1, l =>
    match mulOneSub j l with
    | [] => pass j r []
    | x :: xs => pass j r (x :: xs)

/-- Multiply by `(1 - X^j)^24 (1 - X^(j+1))^24 ⋯` (`k` factors). -/
def prodLoop : Nat → Nat → List Int → List Int
  | 0, _, l => l
  | k + 1, j, l =>
    match pass j 24 l with
    | [] => prodLoop k (j + 1) []
    | x :: xs => prodLoop k (j + 1) (x :: xs)

/-- The coefficients `0, …, N-1` of the series `1`. -/
def one (N : Nat) : List Int := (List.range N).map fun i => if i = 0 then 1 else 0

/-- TODO 1: Optimize this implementation. Keep it total and kernel-reducible. -/
def impl : Nat → Int
  | 0 => 0
  | m + 1 => (prodLoop (m + 1) 1 (one (m + 1))).getD m 0

/-! ### Proof -/

/-- The coefficients `0, …, N-1` of `f`. -/
noncomputable def coeffs (N : Nat) (f : ℤ⟦X⟧) : List Int :=
  (List.range N).map fun i => coeff i f

theorem subRev_eq (acc as bs : List Int) :
    subRev acc as bs = acc.reverse ++ List.zipWith (· - ·) as bs := by
  induction as generalizing acc bs with
  | nil => cases bs <;> simp [subRev]
  | cons a as ih =>
    cases bs with
    | nil => simp [subRev]
    | cons b bs =>
      simp only [subRev]
      split <;> rename_i v h <;> rw [ih, ← h] <;> simp

theorem coeffs_one_sub_mul (N j : Nat) (f : ℤ⟦X⟧) :
    coeffs N ((1 - X ^ j) * f) = mulOneSub j (coeffs N f) := by
  rw [mulOneSub, subRev_eq]
  apply List.ext_getElem
  · simp [coeffs]
  · intro i h1 h2
    simp only [coeffs, List.length_map, List.length_range] at h1
    simp only [coeffs, List.getElem_map, List.getElem_range, List.reverse_nil, List.nil_append,
      List.getElem_zipWith, sub_mul, one_mul, map_sub, coeff_X_pow_mul']
    rw [List.getElem_append]
    by_cases hij : j ≤ i
    · have hl : ¬ i < (List.replicate j (0 : Int)).length := by simp; omega
      simp only [hl, hij, ↓reduceDIte, ↓reduceIte]
      simp [List.getElem_map, List.getElem_range]
    · have hl : i < (List.replicate j (0 : Int)).length := by simp; omega
      simp only [hl, hij, ↓reduceDIte, ↓reduceIte]
      simp

theorem pass_eq (N j r : Nat) (f : ℤ⟦X⟧) :
    pass j r (coeffs N f) = coeffs N ((1 - X ^ j) ^ r * f) := by
  induction r generalizing f with
  | zero => simp [pass]
  | succ r ih =>
    have h : ∀ l : List Int, l = mulOneSub j (coeffs N f) →
        pass j (r + 1) (coeffs N f) = pass j r l := by
      intro l hl
      simp only [pass]
      split <;> rename_i heq <;> rw [← hl] at heq <;> rw [heq]
    rw [h _ rfl, ← coeffs_one_sub_mul, ih, pow_succ, mul_assoc]

theorem prodLoop_eq (N k j : Nat) (f : ℤ⟦X⟧) :
    prodLoop k j (coeffs N f) =
      coeffs N ((∏ i ∈ Finset.range k, (1 - X ^ (j + i)) ^ 24) * f) := by
  induction k generalizing j f with
  | zero => simp [prodLoop]
  | succ k ih =>
    have h : ∀ l : List Int, l = pass j 24 (coeffs N f) →
        prodLoop (k + 1) j (coeffs N f) = prodLoop k (j + 1) l := by
      intro l hl
      simp only [prodLoop]
      split <;> rename_i heq <;> rw [← hl] at heq <;> rw [heq]
    have hp : ∏ i ∈ Finset.range k, (1 - X ^ (j + 1 + i) : ℤ⟦X⟧) ^ 24 =
        ∏ i ∈ Finset.range k, (1 - X ^ (j + (i + 1))) ^ 24 :=
      Finset.prod_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
    rw [h _ rfl, pass_eq, ih, Finset.prod_range_succ', add_zero, hp, mul_assoc]

theorem one_eq (N : Nat) : one N = coeffs N 1 := by
  simp [one, coeffs, coeff_one]

/-- TODO 2: Prove that `impl n` equals `tauSpec n` for every natural number n.
Keep the theorem statement unchanged. -/
theorem impl_correct : ∀ n, impl n = tauSpec n := by
  intro n
  cases n with
  | zero => simp [impl, tauSpec]
  | succ m =>
    rw [impl, tauSpec, coeff_succ_X_mul, one_eq, prodLoop_eq, mul_one]
    have hp : ∏ i ∈ Finset.range (m + 1), (1 - X ^ (1 + i) : ℤ⟦X⟧) ^ 24 =
        ∏ i ∈ Finset.range (m + 1), (1 - X ^ (i + 1)) ^ 24 :=
      Finset.prod_congr rfl fun i _ => by rw [add_comm 1 i]
    simp [List.getD_eq_getElem?_getD, coeffs, hp]

end Submission
