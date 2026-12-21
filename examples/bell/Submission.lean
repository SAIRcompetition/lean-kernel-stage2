import Spec

/-!
Bell numbers modulo a prime `p` by Touchard's congruence

  B(k + p) ≡ B(k) + B(k + 1)  (mod p),

so `B(m) mod p = Σ_k c_k B(k) mod p` where `Σ_k c_k X^k = X^m mod (X^p - X - 1)` over
`ZMod p`. The congruence is proved with the linear functional `L (X ^ n) = B(n)`:
`L (X f) = L (f (X + 1))` (this is `Nat.bell_succ`), hence `L ((X)_k f) = L (f (X + k))`
for the falling factorial `(X)_k`, and `(X)_p = X ^ p - X` over `ZMod p`.

The evaluated path packs a polynomial into one `Nat`, one coefficient per `W`-bit slot,
so that one `Nat` multiplication multiplies two polynomials. Coefficients are reduced
modulo `p` in all slots at once by Barrett reduction (multiply, shift, mask). The first
`p` Bell numbers modulo `p` come from `Nat.bell_succ`, one packed product per step.
Composite `p` falls back to the specification.
-/

open Finset Polynomial

namespace Submission

section Touchard

variable (p : ℕ) [hp : Fact p.Prime]

/-- The linear functional on `(ZMod p)[X]` with `L (X ^ n) = B(n)`. -/
noncomputable def L : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  Polynomial.lsum (fun n => (Nat.bell n : ZMod p) • LinearMap.id)

theorem L_monomial (n : ℕ) (a : ZMod p) : L p (monomial n a) = (Nat.bell n : ZMod p) * a := by
  simp [L, Polynomial.lsum_apply]

theorem L_X_pow (n : ℕ) : L p (X ^ n) = Nat.bell n := by
  rw [← monomial_one_right_eq_X_pow, L_monomial, mul_one]

theorem L_C_mul (a : ZMod p) (f : (ZMod p)[X]) : L p (C a * f) = a * L p f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- `Nat.bell_succ` with the binomial weights on `B(k)`. -/
theorem bell_succ_sum (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ range (n + 1), n.choose k * Nat.bell k := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hk, Nat.sub_sub_self hk]

theorem L_X_mul (f : (ZMod p)[X]) : L p (X * f) = L p (f.comp (X + 1)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_comp, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, show X * (C a * X ^ n) = C a * X ^ (n + 1) by ring,
      L_C_mul, L_X_pow, mul_comp, C_comp, X_pow_comp, L_C_mul, add_pow, map_sum,
      bell_succ_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm (X ^ k), L_C_mul, L_X_pow, mul_comm]

/-- The falling factorial `X (X - 1) ⋯ (X - k + 1)` over `ZMod p`. -/
noncomputable def ff (k : ℕ) : (ZMod p)[X] := ∏ i ∈ range k, (X - C (i : ZMod p))

theorem ff_succ (k : ℕ) : ff p (k + 1) = X * (ff p k).comp (X - 1) := by
  rw [ff, ff, prod_range_succ', Polynomial.prod_comp, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

/-- `L ((X)_k f) = L (f (X + k))`. -/
theorem L_ff_mul (k : ℕ) (f : (ZMod p)[X]) :
    L p (ff p k * f) = L p (f.comp (X + C (k : ZMod p))) := by
  induction k generalizing f with
  | zero => simp [ff]
  | succ k ih =>
    rw [ff_succ, mul_assoc, L_X_mul, mul_comp, comp_assoc,
      show (X - 1 : (ZMod p)[X]).comp (X + 1) = X by simp, comp_X, ih, comp_assoc]
    congr 2
    simp only [add_comp, X_comp, one_comp, Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

/-- Over `ZMod p`, `X (X - 1) ⋯ (X - p + 1) = X ^ p - X`. -/
theorem ff_card : ff p p = X ^ p - X := by
  have hp1 : 1 < p := hp.out.one_lt
  have hmonic : (ff p p).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : (ff p p).natDegree = p := by
    rw [ff, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hmonic' : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)
  have hdeg' : (X ^ p - X : (ZMod p)[X]).natDegree = p := natDegree_X_pow_sub_X hp1
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
  · intro a
    simp only [id, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, sub_zero, ff,
      eval_prod, eval_C]
    exact prod_eq_zero (mem_range.mpr (ZMod.val_lt a)) (by simp)
  · rw [ZMod.card]
    have hne : ff p p ≠ 0 := hmonic.ne_zero
    have hlt := degree_sub_lt_left (p := ff p p) (q := X ^ p - X)
      (by rw [degree_eq_natDegree hne, degree_eq_natDegree hmonic'.ne_zero, hdeg, hdeg'])
      hne (by rw [hmonic.leadingCoeff, hmonic'.leadingCoeff])
    by_cases h0 : ff p p - (X ^ p - X) = 0
    · rw [h0, natDegree_zero]; omega
    · rw [natDegree_lt_iff_degree_lt h0]
      calc _ < (ff p p).degree := hlt
        _ = p := by rw [degree_eq_natDegree hne, hdeg]

/-- **Touchard's congruence**: `B(n + p) = B(n) + B(n + 1)` in `ZMod p`. -/
theorem touchard (n : ℕ) :
    (Nat.bell (n + p) : ZMod p) = Nat.bell n + Nat.bell (n + 1) := by
  have h := L_ff_mul p p (X ^ n)
  rw [ff_card, ZMod.natCast_self, C_0, add_zero, comp_X,
    show (X ^ p - X) * X ^ n = (X ^ (n + p) - X ^ (n + 1) : (ZMod p)[X]) by ring,
    map_sub, L_X_pow, L_X_pow, L_X_pow] at h
  rw [← h]; ring

/-- Touchard's congruence on natural numbers. -/
theorem touchard_nat (n : ℕ) : Nat.bell (n + p) % p = (Nat.bell n + Nat.bell (n + 1)) % p := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, touchard]

/-- `L` vanishes on multiples of `X ^ p - X - 1`. -/
theorem L_q_mul (g : (ZMod p)[X]) : L p ((X ^ p - X - 1) * g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, L_C_mul,
      show (X ^ p - X - 1) * X ^ n = (X ^ (n + p) - X ^ (n + 1) - X ^ n : (ZMod p)[X]) by ring,
      map_sub, map_sub, L_X_pow, L_X_pow, L_X_pow, touchard]
    ring

theorem L_eq_of_dvd {f g : (ZMod p)[X]} (h : (X ^ p - X - 1) ∣ f - g) : L p f = L p g := by
  obtain ⟨r, hr⟩ := h
  rw [← sub_eq_zero, ← map_sub, hr, L_q_mul]

end Touchard

/-! ## Finite power sums -/

section Gs

variable {R : Type*} [CommSemiring R]

/-- `gs x D c = c 0 + c 1 * x + ⋯ + c (D - 1) * x ^ (D - 1)`. -/
def gs (x : R) (D : ℕ) (c : ℕ → R) : R := ∑ k ∈ range D, c k * x ^ k

theorem gs_zero (x : R) (c : ℕ → R) : gs x 0 c = 0 := by simp [gs]

theorem gs_succ (x : R) (D : ℕ) (c : ℕ → R) :
    gs x (D + 1) c = c 0 + x * gs x D (fun k => c (k + 1)) := by
  rw [gs, gs, sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero, mul_one]
  congr 1
  exact sum_congr rfl fun k _ => by ring

theorem gs_add (x : R) (D : ℕ) (a b : ℕ → R) :
    gs x D a + gs x D b = gs x D (fun k => a k + b k) := by
  simp only [gs, ← sum_add_distrib, add_mul]

theorem gs_mul_const (x : R) (D : ℕ) (a : ℕ → R) (m : R) :
    gs x D a * m = gs x D (fun k => a k * m) := by
  rw [gs, sum_mul]
  exact sum_congr rfl fun k _ => by ring

theorem gs_congr (x : R) {D : ℕ} {a b : ℕ → R} (h : ∀ k < D, a k = b k) :
    gs x D a = gs x D b :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

theorem gs_split (x : R) (D E : ℕ) (c : ℕ → R) :
    gs x (D + E) c = gs x D c + x ^ D * gs x E (fun k => c (k + D)) := by
  rw [gs, sum_range_add, gs, gs, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [add_comm D k, pow_add]; ring

theorem gs_extend (x : R) {D E : ℕ} {c : ℕ → R} (hDE : D ≤ E)
    (h : ∀ k, D ≤ k → k < E → c k = 0) : gs x E c = gs x D c := by
  obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le hDE
  have h0 : gs x F (fun k => c (k + D)) = 0 := sum_eq_zero fun k hk => by
    show c (k + D) * x ^ k = 0
    rw [h (k + D) (by omega) (by have := mem_range.mp hk; omega), zero_mul]
  rw [gs_split, h0, mul_zero, add_zero]

/-- Convolution of coefficient sequences. -/
def cv (a b : ℕ → R) (k : ℕ) : R := ∑ i ∈ range (k + 1), a i * b (k - i)

theorem eval_eq_gs (x : R) (f : R[X]) (N : ℕ) (hf : ∀ k, N ≤ k → f.coeff k = 0) :
    f.eval x = gs x N f.coeff := by
  rw [eval_eq_sum, Polynomial.sum_def, gs]
  apply sum_subset
  · intro k hk
    rw [mem_support_iff] at hk
    rw [mem_range]
    by_contra h
    exact hk (hf k (by omega))
  · intro k _ hk
    rw [notMem_support_iff] at hk
    rw [hk, zero_mul]

theorem gs_mul (x : R) (D E : ℕ) (a b : ℕ → R) (ha : ∀ k, D ≤ k → a k = 0)
    (hb : ∀ k, E ≤ k → b k = 0) : gs x D a * gs x E b = gs x (D + E) (cv a b) := by
  have hcoeff : ∀ (N : ℕ) (c : ℕ → R), (∀ k, N ≤ k → c k = 0) →
      ∀ k, (∑ i ∈ range N, monomial i (c i)).coeff k = c k := by
    intro N c hc k
    rw [finsetSum_coeff]
    by_cases h : k < N
    · refine (sum_eq_single (f := fun i => (monomial i (c i)).coeff k) k
        (fun i _ hik => coeff_monomial_of_ne (c i) (Ne.symm hik))
        (fun hk => absurd (mem_range.2 h) hk)).trans ?_
      exact coeff_monomial_same _ _
    · rw [sum_eq_zero (fun i hi => coeff_monomial_of_ne (c i) (by have := mem_range.1 hi; omega)),
        hc k (by omega)]
  set A : R[X] := ∑ i ∈ range D, monomial i (a i)
  set B : R[X] := ∑ i ∈ range E, monomial i (b i)
  have hA : ∀ k, A.coeff k = a k := hcoeff D a ha
  have hB : ∀ k, B.coeff k = b k := hcoeff E b hb
  have hAB : ∀ k, (A * B).coeff k = cv a b k := by
    intro k
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i * B.coeff j)]
    simp only [hA, hB, cv]
  have e1 : A.eval x = gs x D a := by
    rw [eval_eq_gs x A D (fun k hk => by rw [hA]; exact ha k hk)]
    exact gs_congr x fun k _ => hA k
  have e2 : B.eval x = gs x E b := by
    rw [eval_eq_gs x B E (fun k hk => by rw [hB]; exact hb k hk)]
    exact gs_congr x fun k _ => hB k
  rw [← e1, ← e2, ← eval_mul, eval_eq_gs x (A * B) (D + E)]
  · exact gs_congr x fun k _ => hAB k
  · intro k hk
    rw [hAB, cv]
    refine sum_eq_zero fun i hi => ?_
    have hi := mem_range.mp hi
    by_cases h : D ≤ i
    · rw [ha i h, zero_mul]
    · rw [hb (k - i) (by omega), mul_zero]

end Gs

/-! ## Packed natural numbers: `D` slots of `W` bits -/

/-- `pk W D c = Σ_{k < D} c k * 2 ^ (W k)`. -/
abbrev pk (W D : ℕ) (c : ℕ → ℕ) : ℕ := gs (2 ^ W) D c

theorem pk_lt {W : ℕ} : ∀ {D : ℕ} {c : ℕ → ℕ}, (∀ k < D, c k < 2 ^ W) → pk W D c < 2 ^ (W * D)
  | 0, c, _ => by simp [gs_zero]
  | D + 1, c, hc => by
    rw [pk, gs_succ]
    have ih : pk W D (fun k => c (k + 1)) < 2 ^ (W * D) := pk_lt fun k hk => hc (k + 1) (by omega)
    have h0 := hc 0 (by omega)
    calc c 0 + 2 ^ W * gs (2 ^ W) D (fun k => c (k + 1))
        < 2 ^ W + 2 ^ W * gs (2 ^ W) D (fun k => c (k + 1)) := by omega
      _ = 2 ^ W * (pk W D (fun k => c (k + 1)) + 1) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * D) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (W * (D + 1)) := by rw [← pow_add]; ring_nf

theorem pk_split (W D E : ℕ) (c : ℕ → ℕ) :
    pk W (D + E) c = pk W D c + 2 ^ (W * D) * pk W E (fun k => c (k + D)) := by
  rw [pk, gs_split, pow_mul]

theorem pk_div {W D : ℕ} (E : ℕ) {c : ℕ → ℕ} (hc : ∀ k < D, c k < 2 ^ W) :
    pk W (D + E) c / 2 ^ (W * D) = pk W E (fun k => c (k + D)) := by
  rw [pk_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pk_lt hc), zero_add]

theorem pk_mod {W D : ℕ} (E : ℕ) {c : ℕ → ℕ} (hc : ∀ k < D, c k < 2 ^ W) :
    pk W (D + E) c % 2 ^ (W * D) = pk W D c := by
  rw [pk_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt hc)]

/-- Slot `j` of a packed number. -/
theorem pk_slot {W D : ℕ} {c : ℕ → ℕ} (hc : ∀ k < D, c k < 2 ^ W) {j : ℕ} (hj : j < D) :
    pk W D c / 2 ^ (W * j) % 2 ^ W = c j := by
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + E + 1 = j + (1 + E) by ring, pk_div _ (fun k hk => hc k (by omega))]
  rw [show 2 ^ W = 2 ^ (W * 1) by rw [mul_one]]
  rw [pk_mod E (fun k hk => by rw [show k = 0 by omega, zero_add]; exact hc j (by omega))]
  simp [gs_succ, gs_zero]

theorem two_pow_mul_add_and {W u v : ℕ} (X Y : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W) :
    (u + 2 ^ W * X) &&& (v + 2 ^ W * Y) = (u &&& v) + 2 ^ W * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, add_comm u, add_comm v, add_comm (u &&& v),
    Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hv,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hv), Nat.testBit_and, Nat.testBit_and]
  split_ifs <;> rfl

/-- Slotwise `&&&`. -/
theorem pk_and {W : ℕ} : ∀ {D : ℕ} {a m : ℕ → ℕ}, (∀ k < D, a k < 2 ^ W) → (∀ k < D, m k < 2 ^ W) →
    pk W D a &&& pk W D m = pk W D (fun k => a k &&& m k)
  | 0, _, _, _, _ => by simp [gs_zero]
  | D + 1, a, m, ha, hm => by
    rw [pk, pk, pk, gs_succ, gs_succ, gs_succ,
      two_pow_mul_add_and _ _ (ha 0 (by omega)) (hm 0 (by omega)),
      pk_and (fun k hk => ha (k + 1) (by omega)) (fun k hk => hm (k + 1) (by omega))]

/-- The periodic mask `pk W D (fun _ => 2 ^ t - 1)` keeps the low `t` bits of each slot. -/
theorem pk_and_low {W D t : ℕ} {a : ℕ → ℕ} (ha : ∀ k < D, a k < 2 ^ W) (ht : t ≤ W) :
    pk W D a &&& pk W D (fun _ => 2 ^ t - 1) = pk W D (fun k => a k % 2 ^ t) := by
  rw [pk_and ha (fun k _ => by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) ht
    have := Nat.one_le_two_pow (n := t)
    omega)]
  exact gs_congr _ fun k _ => Nat.and_two_pow_sub_one_eq_mod _ _

/-! ## Slotwise Barrett reduction -/

/-- Shift then mask: slot `k` becomes `a k * M / 2 ^ s`. -/
theorem pk_barrett_quot {W s M : ℕ} (hs : s ≤ W) : ∀ (D : ℕ) (a : ℕ → ℕ),
    (∀ k < D, a k * M < 2 ^ W) →
    ((pk W D a * M) >>> s) &&& pk W D (fun _ => 2 ^ (W - s) - 1) = pk W D (fun k => a k * M / 2 ^ s)
  | 0, a, _ => by simp [gs_zero]
  | D + 1, a, ha => by
    have ih := pk_barrett_quot hs D (fun k => a (k + 1)) (fun k hk => ha (k + 1) (by omega))
    simp only [pk] at ih ⊢
    rw [gs_succ, gs_succ, gs_succ, ← ih]
    set Z := gs (2 ^ W) D (fun k => a (k + 1)) * M
    set Q := gs (2 ^ W) D (fun _ => 2 ^ (W - s) - 1)
    have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
    have h1 : (a 0 + 2 ^ W * gs (2 ^ W) D (fun k => a (k + 1))) * M
        = a 0 * M + 2 ^ s * (2 ^ (W - s) * Z) := by
      rw [add_mul]; congr 1; rw [← mul_assoc, ← hW]; simp only [Z]; ring
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
      Nat.shiftRight_eq_div_pow]
    have hu : a 0 * M / 2 ^ s < 2 ^ (W - s) :=
      Nat.div_lt_of_lt_mul (by rw [← hW]; exact ha 0 (by omega))
    have hle : 2 ^ (W - s) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hm : 2 ^ (W - s) - 1 < 2 ^ W := by have := Nat.one_le_two_pow (n := W - s); omega
    set u := a 0 * M / 2 ^ s
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, add_comm u, add_comm (2 ^ (W - s) - 1), add_comm u,
      Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hm,
      Nat.testBit_two_pow_mul_add _ (lt_of_lt_of_le hu hle), Nat.testBit_and,
      Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h1 : i < W - s
    · have h2 : i < W := by omega
      simp [h1, h2]
    · by_cases h2 : i < W
      · have : (a 0 * M).testBit (i + s) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (ha 0 (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h1, h2, this]
      · simp only [h1, h2, ite_false]
        rw [show i - (W - s) = i - W + s by omega, Nat.testBit_div_two_pow]

/-- Barrett division is exact when `c * p < 2 ^ s`. -/
theorem barrett_exact {p s c : ℕ} (hp : 0 < p) (hc : c * p < 2 ^ s) :
    c * (2 ^ s / p + 1) / 2 ^ s = c / p := by
  set M := 2 ^ s / p + 1
  have hdm := Nat.div_add_mod (2 ^ s) p
  have hmod := Nat.mod_lt (2 ^ s) hp
  have h1 : 2 ^ s < p * M := by simp only [M]; rw [mul_add, mul_one]; omega
  have h2 : p * M ≤ 2 ^ s + p := by simp only [M]; rw [mul_add, mul_one]; omega
  have hq1 := Nat.div_mul_le_self c p
  have hq2 : c < (c / p + 1) * p := by
    have := Nat.div_add_mod c p; have := Nat.mod_lt c hp; nlinarith
  apply Nat.div_eq_of_lt_le
  · -- (c / p) * 2 ^ s ≤ c * M
    calc c / p * 2 ^ s ≤ c / p * (p * M) := Nat.mul_le_mul_left _ h1.le
      _ = c / p * p * M := by ring
      _ ≤ c * M := Nat.mul_le_mul_right _ hq1
  · -- c * M < (c / p + 1) * 2 ^ s
    have key : p * (c * M) < p * ((c / p + 1) * 2 ^ s) := by
      calc p * (c * M) = c * (p * M) := by ring
        _ ≤ c * (2 ^ s + p) := Nat.mul_le_mul_left _ h2
        _ = c * 2 ^ s + c * p := by ring
        _ < c * 2 ^ s + 2 ^ s := by omega
        _ = (c + 1) * 2 ^ s := by ring
        _ ≤ (c / p + 1) * p * 2 ^ s := Nat.mul_le_mul_right _ hq2
        _ = p * ((c / p + 1) * 2 ^ s) := by ring
    exact Nat.lt_of_mul_lt_mul_left key

/-- One packed Barrett reduction: every slot is reduced modulo `p`. -/
theorem pk_barrett {W s p D : ℕ} {a : ℕ → ℕ} (hp : 0 < p) (hs : s ≤ W)
    (hap : ∀ k < D, a k * p < 2 ^ s) (haM : ∀ k < D, a k * (2 ^ s / p + 1) < 2 ^ W) :
    pk W D a - (((pk W D a * (2 ^ s / p + 1)) >>> s) &&& pk W D (fun _ => 2 ^ (W - s) - 1)) * p
      = pk W D (fun k => a k % p) := by
  rw [pk_barrett_quot hs D a haM]
  simp only [pk]
  rw [gs_mul_const]
  have h : pk W D a = pk W D (fun k => a k % p) + gs (2 ^ W) D (fun k => a k * (2 ^ s / p + 1) / 2 ^ s * p) := by
    rw [pk, pk, gs_add]
    refine gs_congr _ fun k hk => ?_
    rw [barrett_exact hp (hap k hk), Nat.mod_add_div']
  simp only [pk] at h
  rw [h, Nat.add_sub_cancel]

/-! ## Two slots of width `W` as one slot of width `2W` -/

theorem pk_pair (W : ℕ) : ∀ (D : ℕ) (c : ℕ → ℕ),
    pk W (2 * D) c = pk (2 * W) D (fun j => c (2 * j) + 2 ^ W * c (2 * j + 1))
  | 0, c => by simp [gs_zero]
  | D + 1, c => by
    have ih := pk_pair W D (fun k => c (k + 1 + 1))
    simp only [pk] at ih ⊢
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, gs_succ, gs_succ, gs_succ, ih,
      show (2 : ℕ) ^ (2 * W) = 2 ^ W * 2 ^ W by rw [two_mul, pow_add]]
    have hfun : (fun j => c (2 * j + 1 + 1) + 2 ^ W * c (2 * j + 1 + 1 + 1))
        = (fun j => c (2 * (j + 1)) + 2 ^ W * c (2 * (j + 1) + 1)) := by
      funext j; ring_nf
    rw [hfun]
    simp only [Nat.mul_zero, Nat.zero_add]
    ring

/-! ## The packed implementation -/

/-- `ones w D = Σ_{k < D} 2 ^ (w k)`, the number with `D` slots of width `w` all equal to 1. -/
def ones (w D : ℕ) : ℕ := (2 ^ (w * D) - 1) / (2 ^ w - 1)

/-- Constants for a prime `p`. Polynomials over `ZMod p` are packed into one `Nat` with
`W`-bit slots, one coefficient per slot. `Q1`, `Q2`, `EV` are periodic masks. -/
structure Cfg where
  p : ℕ
  W : ℕ
  s1 : ℕ
  M1 : ℕ
  Q1 : ℕ
  s2 : ℕ
  M2 : ℕ
  Q2 : ℕ
  EV : ℕ
  LOW : ℕ

def cfg (p : ℕ) : Cfg :=
  let C := 3 * p ^ 3
  let s2 := Nat.log2 (C * p) + 1
  let M2 := 2 ^ s2 / p + 1
  let s1 := Nat.log2 (2 * p * p) + 1
  let M1 := 2 ^ s1 / p + 1
  let W := max (Nat.log2 (C * M2) / 2 + 1) (Nat.log2 (2 * p * M1) + 1)
  let D2 := (p + 1) / 2
  { p := p, W := W, s1 := s1, M1 := M1, Q1 := (2 ^ (W - s1) - 1) * ones W p,
    s2 := s2, M2 := M2, Q2 := (2 ^ (2 * W - s2) - 1) * ones (2 * W) D2,
    EV := (2 ^ W - 1) * ones (2 * W) D2, LOW := 2 ^ (W * p) - 1 }

/-- Reduce every slot (values `< 2p`) modulo `p`: Barrett with width `W`. -/
def bar1 (c : Cfg) (F : ℕ) : ℕ := F - (((F * c.M1) >>> c.s1) &&& c.Q1) * c.p

/-- Barrett with width `2W`. -/
def bar2 (c : Cfg) (F : ℕ) : ℕ := F - (((F * c.M2) >>> c.s2) &&& c.Q2) * c.p

/-- Reduce every slot (values `< 3p³`) modulo `p`: split even and odd slots into
`2W`-bit slots, reduce both, and interleave them again. -/
def barW (c : Cfg) (F : ℕ) : ℕ :=
  bar2 c (F &&& c.EV) + (bar2 c ((F >>> c.W) &&& c.EV) <<< c.W)

/-- Reduce a packed polynomial of degree `< 2p - 1` modulo `X ^ p - X - 1` and `p`. -/
def red (c : Cfg) (N : ℕ) : ℕ :=
  let hi := N >>> (c.W * c.p)
  barW c ((N &&& c.LOW) + hi + (hi <<< c.W))

/-- `X ^ m mod (X ^ p - X - 1)`, packed, by square-and-multiply (`fuel ≥ m`). -/
def powX (c : Cfg) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, m =>
    if m = 0 then 1 else
    let h := powX c fuel (m / 2)
    let sq := red c (h * h)
    if m % 2 = 1 then red c (sq <<< c.W) else sq

/-- Step `n ↦ n + 1` on `P` = row `n` of Pascal's triangle and `R` = `B(n), …, B(0)`,
all modulo `p`: the new Bell number is the middle coefficient of `P * R`. -/
def bellLoop (c : Cfg) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, R => R
  | fuel + 1, n, P, R =>
    bellLoop c fuel (n + 1) (bar1 c (P + (P <<< c.W)))
      ((R <<< c.W) + (((P * R) >>> (c.W * n)) &&& (2 ^ c.W - 1)) % c.p)

/-- `B(m) mod p` for a prime `p`. -/
def bellModPrime (p m : ℕ) : ℕ :=
  let c := cfg p
  (((powX c m m * bellLoop c (p - 1) 0 1 1) >>> (c.W * (p - 1))) &&& (2 ^ c.W - 1)) % p

/-! ## Constants -/

theorem ones_eq {w : ℕ} (hw : 0 < w) (D : ℕ) : ones w D = pk w D (fun _ => 1) := by
  have h1 : 1 ≤ 2 ^ w - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw; simp at this; omega
  have key : ∀ D, pk w D (fun _ => 1) * (2 ^ w - 1) + 1 = 2 ^ (w * D) := by
    intro D
    induction D with
    | zero => simp [gs_zero]
    | succ D ih =>
      simp only [pk] at ih ⊢
      rw [gs_succ, show w * (D + 1) = w + w * D by ring, pow_add, ← ih]
      generalize gs (2 ^ w) D (fun _ => 1) = G
      obtain ⟨h, hh⟩ : ∃ h, 2 ^ w = h + 1 := ⟨2 ^ w - 1, by omega⟩
      rw [hh, Nat.add_sub_cancel]
      ring
  rw [ones, ← key D, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem periodic_eq {w : ℕ} (hw : 0 < w) (t D : ℕ) :
    (2 ^ t - 1) * ones w D = pk w D (fun _ => 2 ^ t - 1) := by
  rw [ones_eq hw, mul_comm]
  simp only [pk]
  rw [gs_mul_const]
  exact gs_congr _ fun k _ => one_mul _

section Params

variable {p : ℕ} (hp : 2 ≤ p)
include hp

omit hp in
theorem cfg_s2 : 3 * p ^ 3 * p < 2 ^ (cfg p).s2 := Nat.lt_log2_self

omit hp in
theorem cfg_s1 : 2 * p * p < 2 ^ (cfg p).s1 := Nat.lt_log2_self

omit hp in
theorem cfg_M2 : 3 * p ^ 3 * (cfg p).M2 < 2 ^ (2 * (cfg p).W) := by
  refine lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) ?_)
  have : Nat.log2 (3 * p ^ 3 * (cfg p).M2) / 2 + 1 ≤ (cfg p).W := le_max_left _ _
  omega

omit hp in
theorem cfg_M1 : 2 * p * (cfg p).M1 < 2 ^ (cfg p).W :=
  lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-- `2 ^ s < p * (2 ^ s / p + 1)`. -/
theorem two_pow_lt_mul_M (s : ℕ) : 2 ^ s < p * (2 ^ s / p + 1) := by
  have := Nat.div_add_mod (2 ^ s) p
  have := Nat.mod_lt (2 ^ s) (show 0 < p by omega)
  rw [mul_add, mul_one]; omega

theorem cfg_s1_le : (cfg p).s1 ≤ (cfg p).W := by
  have h1 := two_pow_lt_mul_M hp (cfg p).s1
  have h2 := cfg_M1 (p := p)
  have h3 : p * (cfg p).M1 ≤ 2 * p * (cfg p).M1 := Nat.mul_le_mul_right _ (by omega)
  have : 2 ^ (cfg p).s1 < 2 ^ (cfg p).W := by
    change 2 ^ (cfg p).s1 < p * (2 ^ (cfg p).s1 / p + 1) at h1
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h3 h2))
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)

theorem cfg_C_le_M2 : 3 * p ^ 3 ≤ (cfg p).M2 := by
  have h := cfg_s2 (p := p)
  change 3 * p ^ 3 ≤ 2 ^ (cfg p).s2 / p + 1
  have : 3 * p ^ 3 ≤ 2 ^ (cfg p).s2 / p := (Nat.le_div_iff_mul_le (by omega)).mpr h.le
  omega

theorem cfg_s2_le : (cfg p).s2 ≤ 2 * (cfg p).W := by
  have h1 := two_pow_lt_mul_M hp (cfg p).s2
  have h2 := cfg_M2 (p := p)
  have h3 : p * (cfg p).M2 ≤ 3 * p ^ 3 * (cfg p).M2 :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) p; omega)
  have : 2 ^ (cfg p).s2 < 2 ^ (2 * (cfg p).W) := by
    change 2 ^ (cfg p).s2 < p * (2 ^ (cfg p).s2 / p + 1) at h1
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h3 h2))
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)

theorem cfg_C_lt : 3 * p ^ 3 < 2 ^ (cfg p).W := by
  have h1 := cfg_M2 (p := p)
  have h2 := cfg_C_le_M2 hp
  have h3 : 3 * p ^ 3 * (3 * p ^ 3) < 2 ^ (cfg p).W * 2 ^ (cfg p).W := by
    rw [← pow_add, ← two_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) h1
  exact Nat.mul_self_lt_mul_self_iff.mp h3

theorem cfg_W_pos : 0 < (cfg p).W := by
  have := cfg_s1_le hp
  change 0 < max _ _
  omega

theorem cfg_Q1 : (cfg p).Q1 = pk (cfg p).W p (fun _ => 2 ^ ((cfg p).W - (cfg p).s1) - 1) :=
  periodic_eq (cfg_W_pos hp) _ _

theorem cfg_Q2 : (cfg p).Q2 =
    pk (2 * (cfg p).W) ((p + 1) / 2) (fun _ => 2 ^ (2 * (cfg p).W - (cfg p).s2) - 1) :=
  periodic_eq (by have := cfg_W_pos hp; omega) _ _

theorem cfg_EV : (cfg p).EV = pk (2 * (cfg p).W) ((p + 1) / 2) (fun _ => 2 ^ (cfg p).W - 1) :=
  periodic_eq (by have := cfg_W_pos hp; omega) _ _

end Params

/-! ## Convolution bounds -/

theorem cv_le {a b : ℕ → ℕ} {D α β : ℕ} (ha : ∀ i, a i ≤ α) (ha0 : ∀ i, D ≤ i → a i = 0)
    (hb : ∀ j, b j ≤ β) (k : ℕ) : cv a b k ≤ D * (α * β) := by
  rw [cv]
  calc ∑ i ∈ range (k + 1), a i * b (k - i)
      ≤ ∑ i ∈ range (k + 1), (if i < D then α * β else 0) := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with h
        · exact Nat.mul_le_mul (ha i) (hb _)
        · rw [ha0 i (by omega), zero_mul]
    _ = ∑ i ∈ (range (k + 1)).filter (· < D), α * β := by rw [sum_filter]
    _ = ((range (k + 1)).filter (· < D)).card * (α * β) := by rw [sum_const, smul_eq_mul]
    _ ≤ D * (α * β) := by
        refine Nat.mul_le_mul_right _ ?_
        calc ((range (k + 1)).filter (· < D)).card ≤ (range D).card :=
              card_le_card fun i hi => by
                rw [mem_filter] at hi; exact mem_range.mpr hi.2
          _ = D := card_range D

theorem cv_zero {a b : ℕ → ℕ} {D E : ℕ} (ha0 : ∀ i, D ≤ i → a i = 0)
    (hb0 : ∀ j, E ≤ j → b j = 0) {k : ℕ} (hk : D + E ≤ k + 1) : cv a b k = 0 := by
  rw [cv]
  refine sum_eq_zero fun i hi => ?_
  have hi := mem_range.mp hi
  by_cases h : D ≤ i
  · rw [ha0 i h, zero_mul]
  · rw [hb0 (k - i) (by omega), mul_zero]

/-! ## Polynomials over `ZMod p` -/

/-- The polynomial `Σ_{k < D} c k X ^ k` over `ZMod p`. -/
noncomputable def zp (p D : ℕ) (c : ℕ → ℕ) : (ZMod p)[X] := gs X D (fun k => C (c k : ZMod p))

theorem zp_congr {p D : ℕ} {a b : ℕ → ℕ} (h : ∀ k < D, (a k : ZMod p) = b k) :
    zp p D a = zp p D b :=
  gs_congr _ fun k hk => by rw [h k hk]

theorem zp_add (p D : ℕ) (a b : ℕ → ℕ) : zp p D a + zp p D b = zp p D (fun k => a k + b k) := by
  rw [zp, zp, zp, gs_add]
  exact gs_congr _ fun k _ => by push_cast; rw [C_add]

theorem zp_split (p D E : ℕ) (c : ℕ → ℕ) :
    zp p (D + E) c = zp p D c + X ^ D * zp p E (fun k => c (k + D)) := by
  rw [zp, gs_split]; rfl

theorem zp_succ (p D : ℕ) (c : ℕ → ℕ) :
    zp p (D + 1) c = C (c 0 : ZMod p) + X * zp p D (fun k => c (k + 1)) := by
  rw [zp, gs_succ]; rfl

theorem zp_extend {p D E : ℕ} {c : ℕ → ℕ} (hDE : D ≤ E) (h : ∀ k, D ≤ k → k < E → c k = 0) :
    zp p E c = zp p D c :=
  gs_extend _ hDE fun k h1 h2 => by rw [h k h1 h2, Nat.cast_zero, C_0]

theorem zp_mul (p D E : ℕ) (a b : ℕ → ℕ) (ha : ∀ k, D ≤ k → a k = 0)
    (hb : ∀ k, E ≤ k → b k = 0) : zp p D a * zp p E b = zp p (D + E) (cv a b) := by
  rw [zp, zp, gs_mul _ _ _ _ _ (fun k hk => by rw [ha k hk, Nat.cast_zero, C_0])
    (fun k hk => by rw [hb k hk, Nat.cast_zero, C_0]), zp]
  exact gs_congr _ fun k _ => by simp only [cv, Nat.cast_sum, Nat.cast_mul, map_sum, C_mul]

theorem L_zp (p : ℕ) [Fact p.Prime] (D : ℕ) (c : ℕ → ℕ) :
    L p (zp p D c) = ∑ k ∈ range D, (c k : ZMod p) * Nat.bell k := by
  rw [zp, gs, map_sum]
  exact sum_congr rfl fun k _ => by rw [L_C_mul, L_X_pow]

/-! ## Correctness of the packed steps -/

section Steps

variable {p : ℕ} (hp : 2 ≤ p)
include hp

theorem barW_spec (f : ℕ → ℕ) (hf : ∀ k, f k < 3 * p ^ 3) (hf0 : f (2 * ((p + 1) / 2)) = 0) :
    barW (cfg p) (pk (cfg p).W (2 * ((p + 1) / 2)) f)
      = pk (cfg p).W (2 * ((p + 1) / 2)) (fun k => f k % p) := by
  set W := (cfg p).W
  set D := (p + 1) / 2
  have hC := cfg_C_lt hp
  have hfW : ∀ k, f k < 2 ^ W := fun k => lt_of_lt_of_le (hf k) hC.le
  have hpair : ∀ g : ℕ → ℕ, (∀ k, g k < 2 ^ W) →
      ∀ j < D, g (2 * j) + 2 ^ W * g (2 * j + 1) < 2 ^ (2 * W) := by
    intro g hg j _
    have h1 := hg (2 * j); have h2 := hg (2 * j + 1)
    calc g (2 * j) + 2 ^ W * g (2 * j + 1) < 2 ^ W * (g (2 * j + 1) + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (2 * W) := by rw [← pow_add, two_mul]
  have hlow : ∀ g : ℕ → ℕ, (∀ k, g k < 2 ^ W) →
      pk W (2 * D) g &&& (cfg p).EV = pk (2 * W) D (fun j => g (2 * j)) := by
    intro g hg
    rw [pk_pair, cfg_EV hp, pk_and_low (hpair g hg) (by omega)]
    exact gs_congr _ fun j _ => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg _)]
  have hD : 1 ≤ D := by omega
  have hshift : pk W (2 * D) f >>> W = pk W (2 * D) (fun k => f (k + 1)) := by
    rw [Nat.shiftRight_eq_div_pow]
    have e : 2 * D = 1 + (2 * D - 1) := by omega
    conv_lhs => rw [e]
    rw [show 2 ^ W = 2 ^ (W * 1) by rw [mul_one],
      pk_div _ (fun k _ => hfW k)]
    refine (gs_extend _ (by omega) fun k h1 h2 => ?_).symm
    rw [show k + 1 = 2 * D by omega, hf0]
  have hbar2 : ∀ e : ℕ → ℕ, (∀ j, e j < 3 * p ^ 3) →
      bar2 (cfg p) (pk (2 * W) D e) = pk (2 * W) D (fun j => e j % p) := by
    intro e he
    unfold bar2
    rw [cfg_Q2 hp]
    exact pk_barrett (by omega) (cfg_s2_le hp)
      (fun k _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (he k).le) (cfg_s2 (p := p)))
      (fun k _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (he k).le) (cfg_M2 (p := p)))
  unfold barW
  rw [hlow f hfW, hshift, hlow _ (fun k => hfW (k + 1)), hbar2 _ (fun j => hf _),
    hbar2 _ (fun j => hf _), Nat.shiftLeft_eq, pk_pair]
  simp only [pk]
  rw [gs_mul_const, gs_add]
  exact gs_congr _ fun j _ => by ring

/-- The fold `lo + hi + X·hi` followed by `barW`. -/
theorem red_spec (y : ℕ → ℕ) (hy : ∀ k, y k < p ^ 3) (hy0 : ∀ k, 2 * p - 1 ≤ k → y k = 0) :
    red (cfg p) (pk (cfg p).W (2 * p) y) = pk (cfg p).W p (fun k =>
      if k < p then (y k + y (k + p) + (if k = 0 then 0 else y (k - 1 + p))) % p else 0) := by
  have hC := cfg_C_lt hp
  have hyW : ∀ k, y k < 2 ^ (cfg p).W := fun k => by
    have := hy k; have : p ^ 3 ≤ 3 * p ^ 3 := by omega
    omega
  set g : ℕ → ℕ := fun k => if k = 0 then 0 else y (k - 1 + p)
  have hhi : pk (cfg p).W (2 * p) y >>> ((cfg p).W * p) = pk (cfg p).W p (fun k => y (k + p)) := by
    rw [Nat.shiftRight_eq_div_pow, two_mul, pk_div _ (fun k _ => hyW k)]
  have hlo : pk (cfg p).W (2 * p) y &&& (cfg p).LOW = pk (cfg p).W p y := by
    show pk (cfg p).W (2 * p) y &&& 2 ^ ((cfg p).W * p) - 1 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, two_mul, pk_mod _ (fun k _ => hyW k)]
  have hshl : pk (cfg p).W p (fun k => y (k + p)) <<< (cfg p).W = pk (cfg p).W p g := by
    rw [Nat.shiftLeft_eq, mul_comm]
    have h1 : pk (cfg p).W (p + 1) g = pk (cfg p).W p g :=
      gs_extend _ (by omega) fun k h1 h2 => by
        simp only [g]; rw [ite_eq_right (by omega), hy0 _ (by omega)]
    rw [← h1]
    simp only [pk]
    rw [gs_succ]
    simp [g]
  set f : ℕ → ℕ := fun k => if k < p then y k + y (k + p) + g k else 0
  have hf : ∀ k, f k < 3 * p ^ 3 := by
    intro k
    simp only [f, g]
    split_ifs
    · have := hy k; have := hy (k + p); omega
    · have := hy k; have := hy (k + p); have := hy (k - 1 + p); omega
    · have : 0 < p ^ 3 := by positivity
      omega
  unfold red
  simp only [show (cfg p).p = p from rfl]
  rw [hhi, hlo, hshl]
  simp only [pk]
  rw [gs_add, gs_add]
  have h2 : gs (2 ^ (cfg p).W) p (fun k => y k + y (k + p) + g k) = pk (cfg p).W (2 * ((p + 1) / 2)) f := by
    simp only [pk]
    rw [gs_extend _ (show p ≤ 2 * ((p + 1) / 2) by omega) fun k h1 _ => by
      simp only [f]; rw [ite_eq_right (by omega)]]
    exact gs_congr _ fun k hk => by simp only [f]; rw [ite_eq_left hk]
  rw [h2, barW_spec hp f hf (by simp only [f]; rw [ite_eq_right (by omega)])]
  simp only [pk]
  rw [gs_extend _ (show p ≤ 2 * ((p + 1) / 2) by omega) fun k h1 _ => by
    simp only [f]; rw [ite_eq_right (by omega), Nat.zero_mod]]
  exact gs_congr _ fun k hk => by simp only [f]; rw [ite_eq_left hk, ite_eq_left hk]

theorem red_zp (y : ℕ → ℕ) (hy0 : ∀ k, 2 * p - 1 ≤ k → y k = 0) :
    (X ^ p - X - 1 : (ZMod p)[X]) ∣ zp p p (fun k =>
      if k < p then (y k + y (k + p) + (if k = 0 then 0 else y (k - 1 + p))) % p else 0)
      - zp p (2 * p) y := by
  set g : ℕ → ℕ := fun k => if k = 0 then 0 else y (k - 1 + p)
  set H := zp p p (fun k => y (k + p))
  have h1 : zp p p (fun k =>
      if k < p then (y k + y (k + p) + (if k = 0 then 0 else y (k - 1 + p))) % p else 0)
      = zp p p y + H + zp p p g := by
    rw [zp_add, zp_add]
    exact zp_congr fun k hk => by rw [ite_eq_left hk, ZMod.natCast_mod]
  have h2 : zp p p g = X * H := by
    rw [← zp_extend (E := p + 1) (by omega) fun k h1 h2 => by
      simp only [g]; rw [ite_eq_right (by omega), hy0 _ (by omega)], zp_succ]
    simp [g, H]
  have h3 : zp p (2 * p) y = zp p p y + X ^ p * H := by rw [two_mul, zp_split]
  rw [h1, h2, h3]
  exact ⟨-H, by ring⟩

end Steps

section Main

variable {p : ℕ} (hp : 2 ≤ p)

/-- `A` packs a polynomial with coefficients `< p` that is `X ^ e` modulo `X ^ p - X - 1`. -/
def Rep (p e A : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, A = pk (cfg p).W p a ∧ (∀ k, a k < p) ∧ (∀ k, p ≤ k → a k = 0) ∧
    (X ^ p - X - 1 : (ZMod p)[X]) ∣ zp p p a - X ^ e

include hp

theorem pk_delta (W : ℕ) : pk W p (fun k => if k = 0 then 1 else 0) = 1 := by
  obtain ⟨D, rfl⟩ : ∃ D, p = D + 1 := ⟨p - 1, by omega⟩
  simp only [pk]
  rw [gs_succ, gs, sum_eq_zero fun k _ => by simp]
  simp

theorem rep_one : Rep p 0 1 := by
  refine ⟨fun k => if k = 0 then 1 else 0, (pk_delta hp _).symm, fun k => ?_, fun k hk => ?_, ?_⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; rw [ite_eq_right (by omega)]
  · obtain ⟨D, rfl⟩ : ∃ D, p = D + 1 := ⟨p - 1, by omega⟩
    rw [zp_succ, zp, gs, sum_eq_zero fun k _ => by simp]
    simp

/-- The reduction step shared by squaring and multiplication by `X`. -/
theorem rep_red {e : ℕ} (y : ℕ → ℕ) (hy : ∀ k, y k < p ^ 3) (hy0 : ∀ k, 2 * p - 1 ≤ k → y k = 0)
    (hdvd : (X ^ p - X - 1 : (ZMod p)[X]) ∣ zp p (2 * p) y - X ^ e) :
    Rep p e (red (cfg p) (pk (cfg p).W (2 * p) y)) := by
  refine ⟨_, red_spec hp y hy hy0, fun k => ?_, fun k hk => ?_, ?_⟩
  · by_cases hk : k < p
    · rw [ite_eq_left hk]; exact Nat.mod_lt _ (by omega)
    · rw [ite_eq_right hk]; omega
  · rw [ite_eq_right (by omega)]
  · have := dvd_add (red_zp hp y hy0) hdvd
    rwa [sub_add_sub_cancel] at this

theorem rep_sq {e A : ℕ} (h : Rep p e A) : Rep p (2 * e) (red (cfg p) (A * A)) := by
  obtain ⟨a, rfl, ha, ha0, hdvd⟩ := h
  have hmul : pk (cfg p).W p a * pk (cfg p).W p a = pk (cfg p).W (2 * p) (cv a a) := by
    rw [pk, gs_mul _ _ _ _ _ ha0 ha0, two_mul]
  rw [hmul]
  refine rep_red hp _ (fun k => ?_) (fun k hk => cv_zero ha0 ha0 (by omega)) ?_
  · have h1 := cv_le (a := a) (b := a) (D := p) (α := p - 1) (β := p - 1)
      (fun i => by have := ha i; omega) ha0 (fun j => by have := ha j; omega) k
    have h2 : p * ((p - 1) * (p - 1)) < p ^ 3 := by
      have : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
      calc p * ((p - 1) * (p - 1)) < p * (p * p) := Nat.mul_lt_mul_of_pos_left this (by omega)
        _ = p ^ 3 := by ring
    omega
  · rw [show 2 * p = p + p by ring, ← zp_mul _ _ _ _ _ ha0 ha0, show 2 * e = e + e by ring,
      pow_add, show zp p p a * zp p p a - X ^ e * X ^ e
        = (zp p p a - X ^ e) * (zp p p a + X ^ e) by ring]
    exact Dvd.dvd.mul_right hdvd _

theorem rep_x {e A : ℕ} (h : Rep p e A) : Rep p (e + 1) (red (cfg p) (A <<< (cfg p).W)) := by
  obtain ⟨a, rfl, ha, ha0, hdvd⟩ := h
  set s : ℕ → ℕ := fun k => if k = 0 then 0 else a (k - 1)
  have hs0 : ∀ k, p + 1 ≤ k → s k = 0 := fun k hk => by
    simp only [s]; rw [ite_eq_right (by omega), ha0 _ (by omega)]
  have hshl : pk (cfg p).W p a <<< (cfg p).W = pk (cfg p).W (2 * p) s := by
    rw [Nat.shiftLeft_eq, mul_comm]
    simp only [pk]
    rw [gs_extend _ (show p + 1 ≤ 2 * p by omega) fun k h1 _ => hs0 k h1, gs_succ]
    simp [s]
  rw [hshl]
  refine rep_red hp s (fun k => ?_) (fun k hk => hs0 k (by omega)) ?_
  · simp only [s]
    split_ifs
    · positivity
    · have := ha (k - 1)
      have : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
      omega
  · have hz : zp p (2 * p) s = X * zp p p a := by
      rw [zp_extend (show p + 1 ≤ 2 * p by omega) fun k h1 _ => hs0 k h1, zp_succ]
      simp [s]
    rw [hz, pow_succ, mul_comm (X ^ e), ← mul_sub]
    exact Dvd.dvd.mul_left hdvd _

theorem rep_powX : ∀ fuel m, m ≤ fuel → Rep p m (powX (cfg p) fuel m)
  | 0, m, h => by
    rw [show m = 0 by omega]
    exact rep_one hp
  | fuel + 1, m, h => by
    unfold powX
    by_cases hm : m = 0
    · rw [hm, ite_eq_left rfl]; exact rep_one hp
    · rw [ite_eq_right hm]
      have ih := rep_sq hp (rep_powX fuel (m / 2) (by omega))
      split_ifs with hodd
      · have := rep_x hp ih
        rwa [show 2 * (m / 2) + 1 = m by omega] at this
      · rwa [show 2 * (m / 2) = m by omega] at ih

end Main

section Bell

variable {p : ℕ}

/-- Row `n` of Pascal's triangle modulo `p`, packed. -/
def Pn (p n : ℕ) : ℕ := pk (cfg p).W p (fun i => n.choose i % p)

/-- `B(n), B(n - 1), …, B(0)` modulo `p`, packed. -/
def Rn (p n : ℕ) : ℕ := pk (cfg p).W p (fun j => if j ≤ n then Nat.bell (n - j) % p else 0)

variable (hp : 2 ≤ p)
include hp

theorem bell_step {n : ℕ} (hn : n + 1 < p) :
    (((Pn p n * Rn p n) >>> ((cfg p).W * n)) &&& (2 ^ (cfg p).W - 1)) % p
      = Nat.bell (n + 1) % p := by
  set P : ℕ → ℕ := fun i => n.choose i % p
  set R : ℕ → ℕ := fun j => if j ≤ n then Nat.bell (n - j) % p else 0
  have hP0 : ∀ i, p ≤ i → P i = 0 := fun i hi => by
    simp only [P]; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mod]
  have hR0 : ∀ j, p ≤ j → R j = 0 := fun j hj => by
    simp only [R]; rw [ite_eq_right (by omega)]
  have hPle : ∀ i, P i ≤ p - 1 := fun i => by
    have := Nat.mod_lt (n.choose i) (show 0 < p by omega); simp only [P]; omega
  have hRle : ∀ j, R j ≤ p - 1 := fun j => by
    simp only [R]; split_ifs
    · have := Nat.mod_lt (Nat.bell (n - j)) (show 0 < p by omega); omega
    · omega
  have hmul : Pn p n * Rn p n = pk (cfg p).W (p + p) (cv P R) := by
    rw [Pn, Rn, pk, gs_mul _ _ _ _ _ hP0 hR0]
  have hcv : ∀ k, cv P R k < 2 ^ (cfg p).W := by
    intro k
    have h1 := cv_le (a := P) (b := R) (D := p) (α := p - 1) (β := p - 1) hPle hP0 hRle k
    have h2 : p * ((p - 1) * (p - 1)) < 3 * p ^ 3 := by
      have : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
      calc p * ((p - 1) * (p - 1)) < p * (p * p) := Nat.mul_lt_mul_of_pos_left this (by omega)
        _ ≤ 3 * p ^ 3 := by ring_nf; omega
    have := cfg_C_lt hp
    omega
  rw [hmul, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    pk_slot (fun k _ => hcv k) (by omega), cv]
  have hsum : ∑ i ∈ range (n + 1), P i * R (n - i)
      = ∑ i ∈ range (n + 1), n.choose i % p * (Nat.bell i % p) := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp only [P, R]
    rw [ite_eq_left (by omega), show n - (n - i) = i by omega]
  rw [hsum, ← ZMod.natCast_eq_natCast_iff', bell_succ_sum]
  push_cast [ZMod.natCast_mod]
  rfl

theorem pascal_step {n : ℕ} (hn : n + 1 < p) :
    bar1 (cfg p) (Pn p n + (Pn p n <<< (cfg p).W)) = Pn p (n + 1) := by
  set v : ℕ → ℕ := fun i => n.choose i % p + (if i = 0 then 0 else n.choose (i - 1) % p)
  have hshl : Pn p n <<< (cfg p).W = pk (cfg p).W p (fun i => if i = 0 then 0 else n.choose (i - 1) % p) := by
    rw [Pn, Nat.shiftLeft_eq, mul_comm]
    simp only [pk]
    obtain ⟨D, rfl⟩ : ∃ D, p = D + 1 := ⟨p - 1, by omega⟩
    have hext : gs (2 ^ (cfg (D + 1)).W) (D + 1) (fun i => n.choose i % (D + 1))
        = gs (2 ^ (cfg (D + 1)).W) D (fun i => n.choose i % (D + 1)) :=
      gs_extend _ (by omega) fun k h1 _ => by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mod]
    rw [hext]
    conv_rhs => rw [gs_succ]
    simp
  have hsum : Pn p n + (Pn p n <<< (cfg p).W) = pk (cfg p).W p v := by
    rw [hshl, Pn]; simp only [pk]; rw [gs_add]
  have hv : ∀ i, v i < 2 * p := fun i => by
    have := Nat.mod_lt (n.choose i) (show 0 < p by omega)
    have := Nat.mod_lt (n.choose (i - 1)) (show 0 < p by omega)
    simp only [v]; split_ifs <;> omega
  unfold bar1
  rw [hsum, cfg_Q1 hp]
  rw [show (cfg p).M1 = 2 ^ (cfg p).s1 / p + 1 from rfl, show (cfg p).p = p from rfl,
    pk_barrett (by omega) (cfg_s1_le hp)
      (fun k _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (hv k).le) (cfg_s1 (p := p)))
      (fun k _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (hv k).le) (cfg_M1 (p := p))), Pn]
  refine gs_congr _ fun i _ => ?_
  simp only [v]
  rcases i with _ | j
  · simp
  · rw [ite_eq_right (by omega), Nat.choose_succ_succ', ← Nat.add_mod, add_comm,
      Nat.add_sub_cancel]

theorem r_step {n : ℕ} (hn : n + 1 < p) :
    (Rn p n <<< (cfg p).W) + Nat.bell (n + 1) % p = Rn p (n + 1) := by
  obtain ⟨D, rfl⟩ : ∃ D, p = D + 1 := ⟨p - 1, by omega⟩
  rw [Rn, Rn, Nat.shiftLeft_eq, mul_comm]
  simp only [pk]
  have hext : gs (2 ^ (cfg (D + 1)).W) (D + 1)
        (fun j => if j ≤ n then Nat.bell (n - j) % (D + 1) else 0)
      = gs (2 ^ (cfg (D + 1)).W) D (fun j => if j ≤ n then Nat.bell (n - j) % (D + 1) else 0) :=
    gs_extend _ (by omega) fun k h1 _ => by rw [ite_eq_right (by omega)]
  rw [hext]
  conv_rhs => rw [gs_succ]
  rw [add_comm]
  congr 1
  simp

theorem bellLoop_spec : ∀ fuel n, n + fuel + 1 ≤ p →
    bellLoop (cfg p) fuel n (Pn p n) (Rn p n) = Rn p (n + fuel)
  | 0, n, _ => rfl
  | fuel + 1, n, h => by
    unfold bellLoop
    rw [pascal_step hp (by omega), show (cfg p).p = p from rfl, bell_step hp (by omega),
      r_step hp (by omega), bellLoop_spec fuel (n + 1) (by omega)]
    ring_nf

omit hp in
theorem Pn_zero (hp : 2 ≤ p) : Pn p 0 = 1 := by
  rw [Pn, ← pk_delta hp (cfg p).W]
  refine gs_congr _ fun i _ => ?_
  rcases i with _ | i
  · simp [Nat.mod_eq_of_lt (show 1 < p by omega)]
  · simp

omit hp in
theorem Rn_zero (hp : 2 ≤ p) : Rn p 0 = 1 := by
  rw [Rn, ← pk_delta hp (cfg p).W]
  refine gs_congr _ fun i _ => ?_
  rcases i with _ | i
  · simp [Nat.mod_eq_of_lt (show 1 < p by omega)]
  · simp

end Bell

/-- The main theorem: the packed computation gives `B(m) mod p` for every prime `p`. -/
theorem bellModPrime_eq {p : ℕ} (hpp : p.Prime) (m : ℕ) : bellModPrime p m = Nat.bell m % p := by
  have := Fact.mk hpp
  have hp := hpp.two_le
  have hloop : bellLoop (cfg p) (p - 1) 0 1 1 = Rn p (p - 1) := by
    have := bellLoop_spec hp (p - 1) 0 (by omega)
    rwa [Pn_zero hp, Rn_zero hp, zero_add] at this
  obtain ⟨a, hA, ha, ha0, hdvd⟩ := rep_powX hp m m le_rfl
  set R : ℕ → ℕ := fun j => if j ≤ p - 1 then Nat.bell (p - 1 - j) % p else 0
  have hR0 : ∀ j, p ≤ j → R j = 0 := fun j hj => by simp only [R]; rw [ite_eq_right (by omega)]
  have hRle : ∀ j, R j ≤ p - 1 := fun j => by
    simp only [R]; split_ifs
    · have := Nat.mod_lt (Nat.bell (p - 1 - j)) (show 0 < p by omega); omega
    · omega
  have hmul : pk (cfg p).W p a * Rn p (p - 1) = pk (cfg p).W (p + p) (cv a R) := by
    rw [Rn, pk, gs_mul _ _ _ _ _ ha0 hR0]
  have hcv : ∀ k, cv a R k < 2 ^ (cfg p).W := by
    intro k
    have h1 := cv_le (a := a) (b := R) (D := p) (α := p - 1) (β := p - 1)
      (fun i => by have := ha i; omega) ha0 hRle k
    have h2 : p * ((p - 1) * (p - 1)) < 3 * p ^ 3 := by
      have : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
      calc p * ((p - 1) * (p - 1)) < p * (p * p) := Nat.mul_lt_mul_of_pos_left this (by omega)
        _ ≤ 3 * p ^ 3 := by ring_nf; omega
    have := cfg_C_lt hp
    omega
  unfold bellModPrime
  dsimp only
  rw [hloop, hA, hmul, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    pk_slot (fun k _ => hcv k) (by omega), cv, show p - 1 + 1 = p by omega]
  have hsum : ∑ i ∈ range p, a i * R (p - 1 - i) = ∑ i ∈ range p, a i * (Nat.bell i % p) := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp only [R]
    rw [ite_eq_left (by omega), show p - 1 - (p - 1 - i) = i by omega]
  rw [hsum, ← ZMod.natCast_eq_natCast_iff']
  push_cast [ZMod.natCast_mod]
  rw [← L_X_pow p m, ← L_eq_of_dvd p hdvd, L_zp]

/-! ## Primality by trial division -/

def hasDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if d * d ≤ p then (p % d == 0 || hasDivFrom p fuel (d + 1)) else false

def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && !hasDivFrom p p 2

theorem hasDivFrom_of {p d : ℕ} (hd : d * d ≤ p) (hdiv : p % d = 0) :
    ∀ fuel d0, d0 ≤ d → d - d0 < fuel → hasDivFrom p fuel d0 = true
  | 0, _, _, h => by omega
  | fuel + 1, d0, h1, h2 => by
    unfold hasDivFrom
    rw [ite_eq_left (le_trans (Nat.mul_le_mul h1 h1) hd)]
    by_cases h : d0 = d
    · subst h; simp [hdiv]
    · rw [hasDivFrom_of hd hdiv fuel (d0 + 1) (by omega) (by omega), Bool.or_true]

theorem isPrimeTD_prime {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hle := Nat.minFac_le (show 0 < p by omega)
  have := hasDivFrom_of (p := p) (d := p.minFac) (by rw [← sq]; exact hmin)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)) p 2 hm2 (by omega)
  rw [this] at hnd; exact absurd hnd (by decide)

/-! ## The submission -/

def impl (n : ℕ) : ℕ :=
  if isPrimeTD (n >>> 64) then bellModPrime (n >>> 64) (n &&& 0xFFFFFFFFFFFFFFFF)
  else Nat.bell (n &&& 0xFFFFFFFFFFFFFFFF) % (n >>> 64)

theorem impl_correct : ∀ n, impl n = bellSpec n := by
  intro n
  unfold impl bellSpec
  split_ifs with h
  · exact bellModPrime_eq (isPrimeTD_prime h) _
  · rfl

end Submission
