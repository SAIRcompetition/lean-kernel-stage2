import Spec

/-!
Fast method: Euler's pentagonal number theorem and Kronecker substitution.

By the pentagonal number theorem (in Mathlib), the product `∏ (1 - X^k)` has the coefficients
of Euler's series `E = ∑ (-1)^k X^(k(3k-1)/2)` (sum over all integers `k`), so for `n ≥ 1`,
`τ(n)` is the coefficient of `X^(n-1)` in `E^24`. A series is truncated below `X^n` and packed into one
natural number `∑ f_i 2^(s i)` modulo `2^(s n)` (Kronecker substitution `X ↦ 2^s`). Then
`E^24` costs five products of big numbers, which the kernel computes with GMP:

1. `build` packs the `J` terms of `E` below `X^n` (`J` is about `1.6 √n`), halving the list of
   terms; the signs are kept as an `Int`.
2. `E^2, E^3, E^6, E^12` are reduced modulo `2^(s n)`; the last product `E^24` is not.
3. `decode` reads slot `n - 1` of that product as a signed integer.

The slots do not overflow. Below `X^n`, `E` has `J` terms with coefficients `±1`, so every
coefficient of `E^24` below `X^n` has absolute value at most `J^23`, and the slot width
`s = 23 (log2 J + 1) + 1` holds such a value with its sign.
-/

open PowerSeries Filter

namespace Submission

/-! ### Computation -/

/-- The generalized pentagonal numbers in increasing order, `0, 1, 2, 5, 7, 12, 15, …`:
`pq (2k - 1) = k(3k - 1)/2` and `pq (2k) = k(3k + 1)/2`. -/
def pq (j : Nat) : Nat :=
  if j % 2 = 1 then (j + 1) / 2 * (3 * ((j + 1) / 2) - 1) / 2
  else j / 2 * (3 * (j / 2) + 1) / 2

/-- The coefficient `(-1)^k`, `k = (j + 1) / 2`, of `X^(pq j)` in Euler's series. -/
def sg (j : Nat) : Int := if (j + 1) / 2 % 2 = 0 then 1 else -1

/-- `v * 2^k`, by a shift of the magnitude. -/
def shl : Int → Nat → Int
  | .ofNat x, k => .ofNat (x <<< k)
  | .negSucc x, k => -(Int.ofNat ((x + 1) <<< k))

/-- `∑_{i<k} sg (j+i) * 2^(s * (pq (j+i) - pq a))`, term by term. Used only if `build` runs
out of fuel, which does not happen for `b - a ≤ 2^63`, so not on the test ranges. -/
def naive (s a : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, j => shl (sg j) (s * (pq j - pq a)) + naive s a k (j + 1)

/-- `∑_{a ≤ j < b} sg j * 2^(s * (pq j - pq a))`, by halving the range of `j`. -/
def build (s : Nat) : Nat → Nat → Nat → Int
  | 0, a, b => naive s a (b - a) a
  | f + 1, a, b =>
    if b ≤ a + 1 then (if a < b then sg a else 0)
    else
      let m := (a + b) / 2
      build s f a m + shl (build s f m b) (s * (pq m - pq a))

/-- The least `j' ≥ j` with `N ≤ pq j'` (a value with `N ≤ pq` when the fuel runs out). -/
def count (N : Nat) : Nat → Nat → Nat
  | 0, j => j + N
  | f + 1, j => if N ≤ pq j then j else count N f (j + 1)

/-- Slot width for `J` terms: `2 J^23 + 1 ≤ 2^(slot J)`. -/
def slot (J : Nat) : Nat := 23 * (Nat.log2 J + 1) + 1

/-- Slot `N - 1` of `x`, read as a signed integer: round off the lower slots, take `s` bits,
and subtract `2^s` from values at least `2^(s-1)`. -/
def decode (s N x : Nat) : Int :=
  let H := s * (N - 1)
  let q := ((x + (1 <<< H >>> 1)) >>> H) &&& ((1 <<< s) - 1)
  if q < 1 <<< (s - 1) then (q : Int) else (q : Int) - ((1 <<< s : Nat) : Int)

/-- The coefficient of `X^(N-1)` in `E^24`, for `N ≥ 1`. -/
def fast (N : Nat) : Int :=
  let J := count N (N + 1) 0
  let s := slot J
  let M := 1 <<< (s * N)
  let mask := M - 1
  let e := (build s 64 0 J % (M : Int)).toNat
  let e2 := (e * e) &&& mask
  let e3 := (e2 * e) &&& mask
  let e6 := (e3 * e3) &&& mask
  let e12 := (e6 * e6) &&& mask
  decode s N (e12 * e12)

def impl : Nat → Int
  | 0 => 0
  | n + 1 => fast (n + 1)

/-! ### Proof -/

/-! #### Pentagonal numbers in increasing order -/

/-- The index `j` of `pq` as the integer `k` of Mathlib's `pentagonal k`: `0, 1, -1, 2, -2, …`. -/
def zz (j : Nat) : Int :=
  if j % 2 = 1 then (((j + 1) / 2 : Nat) : Int) else -((j / 2 : Nat) : Int)

theorem zz_even (k : Nat) : zz (2 * k) = -(k : Int) := by
  have h1 : ¬ (2 * k) % 2 = 1 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [zz, ite_eq_right h1, h2]

theorem zz_odd (k : Nat) : zz (2 * k + 1) = ((k + 1 : Nat) : Int) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [zz, ite_eq_left h1, h2]

theorem pq_even (k : Nat) : pq (2 * k) = k * (3 * k + 1) / 2 := by
  have h1 : ¬ (2 * k) % 2 = 1 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [pq, ite_eq_right h1, h2]

theorem pq_odd (k : Nat) : pq (2 * k + 1) = (k + 1) * (3 * (k + 1) - 1) / 2 := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [pq, ite_eq_left h1, h2]

theorem pq_eq (j : Nat) : pq j = pentagonal (zz j) := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_pentagonal]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pq_even, zz_even, Int.natCast_ediv]
    push_cast
    congr 1
    ring
  · rw [pq_odd, zz_odd, Int.natCast_ediv]
    push_cast [Nat.cast_sub (show 1 ≤ 3 * (k + 1) by omega)]
    congr 1

theorem pq_lt_succ (j : Nat) : pq j < pq (j + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pq_eq, pq_eq, zz_even, zz_odd]
    push_cast
    exact pentagonal_neg_lt_pentagonal_add_one (by positivity)
  · rw [pq_eq, pq_eq, zz_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, zz_even]
    exact pentagonal_lt_pentagonal_neg (by positivity)

theorem pq_strictMono : StrictMono pq := strictMono_nat_of_lt_succ pq_lt_succ

theorem sg_eq (j : Nat) : sg j = ((zz j).negOnePow : ℤ) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [zz_even, Int.negOnePow_neg]
    have h : (2 * k + 1) / 2 = k := by omega
    rcases Nat.even_or_odd k with hk | hk
    · rw [Int.negOnePow_even _ ((Int.even_natCast k).mpr hk)]
      simp [sg, h, Nat.even_iff.mp hk]
    · rw [Int.negOnePow_odd _ ((Int.odd_natCast k).mpr hk)]
      simp [sg, h, Nat.odd_iff.mp hk]
  · rw [zz_odd]
    have h : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rcases Nat.even_or_odd (k + 1) with hk | hk
    · rw [Int.negOnePow_even _ ((Int.even_natCast (k + 1)).mpr hk)]
      simp [sg, h, Nat.even_iff.mp hk]
    · rw [Int.negOnePow_odd _ ((Int.odd_natCast (k + 1)).mpr hk)]
      simp [sg, h, Nat.odd_iff.mp hk]

theorem zz_surj (z : ℤ) : ∃ j, zz j = z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · cases n with
    | zero => exact ⟨0, by simp [zz]⟩
    | succ n => exact ⟨2 * n + 1, zz_odd n⟩
  · exact ⟨2 * n, zz_even n⟩

theorem count_spec (N f j : Nat) : N ≤ pq (count N f j) := by
  induction f generalizing j with
  | zero => rw [count]; exact le_trans (Nat.le_add_left N j) (pq_strictMono.id_le (j + N))
  | succ f ih =>
    rw [count]
    split_ifs with h
    · exact h
    · exact ih _

/-! #### Euler's series below `X^N`: a polynomial with `J` terms -/

/-- The terms `j < J` of Euler's series. -/
noncomputable def P (J : Nat) : Polynomial ℤ :=
  ∑ j ∈ Finset.range J, Polynomial.C (sg j) * Polynomial.X ^ pq j

theorem coeff_P (J i : Nat) :
    (P J).coeff i = ∑ j ∈ Finset.range J, if i = pq j then sg j else 0 := by
  simp [P]

theorem coeff_P_eq (N J i : Nat) (hJ : N ≤ pq J) (hi : i < N) :
    (P J).coeff i = coeff i (pentagonalSeries ℤ) := by
  rw [coeff_P]
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨j, rfl⟩ := zz_surj z
    have hj : j < J := pq_strictMono.lt_iff_lt.mp (by rw [pq_eq]; omega)
    rw [coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single j]
    · rw [ite_eq_left (pq_eq j).symm, sg_eq, Int.cast_id]
    · intro b _ hb
      rw [ite_eq_right]
      rw [← pq_eq]
      intro h
      exact hb (pq_strictMono.injective h).symm
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    rintro rfl
    exact h ⟨zz j, (pq_eq j).symm⟩

theorem trunc_P (N J : Nat) (hJ : N ≤ pq J) :
    trunc N ((P J : Polynomial ℤ) : ℤ⟦X⟧) = trunc N (pentagonalSeries ℤ) := by
  ext i
  rw [coeff_trunc, coeff_trunc]
  split_ifs with h
  · rw [Polynomial.coeff_coe, coeff_P_eq N J i hJ h]
  · rfl

theorem coe_P (J : Nat) :
    ((P J : Polynomial ℤ) : ℤ⟦X⟧) = ∑ j ∈ Finset.range J, C (sg j) * X ^ pq j := by
  ext i
  rw [Polynomial.coeff_coe, coeff_P, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul_X_pow]

/-! #### Kronecker substitution `X ↦ 2^s` modulo `2^(s N)` -/

/-- Kronecker substitution `X ↦ 2^s` of the coefficients below `X^N`, in `ℤ / 2^(s N)`. -/
noncomputable def kron (s N : ℕ) (f : ℤ⟦X⟧) : ZMod (2 ^ (s * N)) :=
  Polynomial.aeval ((2 : ZMod (2 ^ (s * N))) ^ s) (trunc N f)

theorem aeval_trunc_coe (s N : ℕ) (p : Polynomial ℤ) :
    Polynomial.aeval ((2 : ZMod (2 ^ (s * N))) ^ s) (trunc N (p : ℤ⟦X⟧)) =
      Polynomial.aeval ((2 : ZMod (2 ^ (s * N))) ^ s) p := by
  set x := (2 : ZMod (2 ^ (s * N))) ^ s
  have h0 : ∀ i, N ≤ i → x ^ i = 0 := by
    intro i hi
    have : x ^ N = 0 := by
      rw [← pow_mul]
      exact_mod_cast ZMod.natCast_self (2 ^ (s * N))
    rw [← Nat.add_sub_cancel' hi, pow_add, this, zero_mul]
  have hM : (trunc N (p : ℤ⟦X⟧)).natDegree < p.natDegree + N + 1 := by
    cases N with
    | zero => simp
    | succ n => have := natDegree_trunc_lt (p : ℤ⟦X⟧) n; omega
  rw [Polynomial.aeval_eq_sum_range' hM,
    Polynomial.aeval_eq_sum_range' (by omega : p.natDegree < p.natDegree + N + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_trunc]
  split_ifs with h
  · rw [Polynomial.coeff_coe]
  · rw [h0 i (by omega), smul_zero, smul_zero]

theorem kron_mul (s N : ℕ) (f g : ℤ⟦X⟧) : kron s N (f * g) = kron s N f * kron s N g := by
  rw [kron, kron, kron, ← map_mul, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
    aeval_trunc_coe]

theorem kron_pow (s N : ℕ) (f : ℤ⟦X⟧) (k : ℕ) : kron s N (f ^ (k + 1)) = kron s N f ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, kron_mul, ih, ← pow_succ]

theorem kron_eq_sum (s N : ℕ) (hN : 1 ≤ N) (f : ℤ⟦X⟧) :
    kron s N f = ((∑ i ∈ Finset.range N, coeff i f * 2 ^ (s * i) : ℤ) : ZMod (2 ^ (s * N))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [kron, Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt f n)]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_trunc, ite_eq_left (Finset.mem_range.mp hi), zsmul_eq_mul, ← pow_mul]

theorem kron_pent (s N J : ℕ) (hJ : N ≤ pq J) :
    kron s N (pentagonalSeries ℤ) =
      ((∑ j ∈ Finset.range J, sg j * 2 ^ (s * pq j) : ℤ) : ZMod (2 ^ (s * N))) := by
  rw [kron, ← trunc_P N J hJ, aeval_trunc_coe, P]
  simp [map_sum, pow_mul]

/-! #### The divide-and-conquer build -/

theorem shl_eq (v : Int) (k : Nat) : shl v k = v * 2 ^ k := by
  cases v with
  | ofNat x => simp [shl, Nat.shiftLeft_eq]
  | negSucc x =>
    simp [shl, Nat.shiftLeft_eq, Int.negSucc_eq]
    ring

theorem naive_eq (s a k j : Nat) :
    naive s a k j = ∑ i ∈ Finset.range k, sg (j + i) * 2 ^ (s * (pq (j + i) - pq a)) := by
  induction k generalizing j with
  | zero => simp [naive]
  | succ k ih =>
    rw [naive, shl_eq, ih, Finset.sum_range_succ', add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show j + 1 + i = j + (i + 1) by omega]

theorem build_eq (s f a b : Nat) :
    build s f a b = ∑ j ∈ Finset.Ico a b, sg j * 2 ^ (s * (pq j - pq a)) := by
  induction f generalizing a b with
  | zero => rw [build, naive_eq, Finset.sum_Ico_eq_sum_range]
  | succ f ih =>
    rw [build]
    split_ifs with h1 h2
    · obtain rfl : b = a + 1 := by omega
      simp
    · rw [Finset.Ico_eq_empty_of_le (by omega)]
      simp
    · dsimp only
      rw [ih, ih, shl_eq, ← Finset.sum_Ico_consecutive _ (show a ≤ (a + b) / 2 by omega)
        (show (a + b) / 2 ≤ b by omega), Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h3 : pq a ≤ pq ((a + b) / 2) := pq_strictMono.monotone (by omega)
      have h4 : pq ((a + b) / 2) ≤ pq j := pq_strictMono.monotone hj.1
      rw [mul_assoc, ← pow_add, ← mul_add]
      congr 3
      omega

theorem build_root (s f J : Nat) :
    build s f 0 J = ∑ j ∈ Finset.range J, sg j * 2 ^ (s * pq j) := by
  rw [build_eq, Finset.range_eq_Ico]
  have : pq 0 = 0 := rfl
  simp [this]

/-! #### The coefficient bound `|[X^i] E^24| ≤ J^23` -/

theorem coeff_mul_congr (N : Nat) (f g h : ℤ⟦X⟧) (hfg : ∀ i < N, coeff i f = coeff i g)
    (i : Nat) (hi : i < N) : coeff i (f * h) = coeff i (g * h) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [hfg p.1 (by omega)]

theorem coeff_P_mul (J i : Nat) (h : ℤ⟦X⟧) :
    coeff i ((P J : ℤ⟦X⟧) * h) =
      ∑ j ∈ Finset.range J, sg j * (if pq j ≤ i then coeff (i - pq j) h else 0) := by
  rw [coe_P, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

theorem abs_coeff_pent (i : Nat) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or z.negOnePow with h | h <;> simp [h]
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    simp

theorem abs_sg (j : Nat) : |sg j| = 1 := by
  unfold sg
  split_ifs <;> simp

theorem bound (N J : Nat) (hJ : N ≤ pq J) (k : Nat) :
    ∀ i < N, |coeff i (pentagonalSeries ℤ ^ (k + 1))| ≤ (J : ℤ) ^ k := by
  induction k with
  | zero => intro i _; simpa using abs_coeff_pent i
  | succ k ih =>
    intro i hi
    have hE : ∀ i < N, coeff i (pentagonalSeries ℤ) = coeff i ((P J : Polynomial ℤ) : ℤ⟦X⟧) :=
      fun i hi => by rw [Polynomial.coeff_coe, coeff_P_eq N J i hJ hi]
    rw [pow_succ', coeff_mul_congr N _ _ _ hE i hi, coeff_P_mul]
    calc _ ≤ ∑ j ∈ Finset.range J, |sg j * (if pq j ≤ i then
            coeff (i - pq j) (pentagonalSeries ℤ ^ (k + 1)) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J, (J : ℤ) ^ k := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_sg, one_mul]
          split_ifs with hj
          · exact ih _ (by omega)
          · simp
      _ = (J : ℤ) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']

/-! #### Reading the top slot -/

theorem partial_bound (s B : Nat) (c : ℕ → ℤ) (hB : 2 * B + 1 ≤ 2 ^ s) (n : Nat)
    (hc : ∀ i < n, |c i| ≤ B) :
    2 * |∑ i ∈ Finset.range n, c i * 2 ^ (s * i)| + 1 ≤ 2 ^ (s * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 := hc n (by omega)
    have hP : (0 : ℤ) < 2 ^ (s * n) := by positivity
    have h3 : |∑ i ∈ Finset.range n, c i * 2 ^ (s * i) + c n * 2 ^ (s * n)| ≤
        |∑ i ∈ Finset.range n, c i * 2 ^ (s * i)| + |c n| * 2 ^ (s * n) := by
      calc _ ≤ |∑ i ∈ Finset.range n, c i * 2 ^ (s * i)| + |c n * 2 ^ (s * n)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos hP]
    have hB' : (2 * B + 1 : ℤ) ≤ 2 ^ s := by exact_mod_cast hB
    have h4 : (2 : ℤ) ^ (s * (n + 1)) = 2 ^ s * 2 ^ (s * n) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right h2 hP.le
    have h6 := mul_le_mul_of_nonneg_right hB' hP.le
    nlinarith

theorem balanced (c Q : ℤ) (q : ℕ) (hQ : 0 < Q) (hc1 : -Q ≤ c) (hc2 : c < Q)
    (hq : (q : ℤ) = c % (2 * Q)) :
    (if (q : ℤ) < Q then (q : ℤ) else (q : ℤ) - 2 * Q) = c := by
  by_cases h : 0 ≤ c
  · rw [Int.emod_eq_of_lt h (by omega)] at hq
    rw [ite_eq_left (by omega)]
    exact hq
  · have : c % (2 * Q) = c + 2 * Q := by
      rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this] at hq
    rw [ite_eq_right (by omega)]
    omega

theorem decode_eq (s N x B : ℕ) (c : ℕ → ℤ) (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hB : 2 * B + 1 ≤ 2 ^ s) (hc : ∀ i < N, |c i| ≤ B)
    (hx : (x : ZMod (2 ^ (s * N))) =
      ((∑ i ∈ Finset.range N, c i * 2 ^ (s * i) : ℤ) : ZMod (2 ^ (s * N)))) :
    decode s N x = c (N - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hL := partial_bound (r + 1) B c hB n (fun i hi => hc i (by omega))
  set L := ∑ i ∈ Finset.range n, c i * 2 ^ ((r + 1) * i) with hLdef
  rw [Finset.sum_range_succ, ← hLdef, ← Int.cast_natCast,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at hx
  obtain ⟨t, ht⟩ := hx
  have hcn := hc n (by omega)
  unfold decode
  simp only [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_sub_cancel, pow_one]
  set P : ℕ := 2 ^ ((r + 1) * n) with hP
  set q := (x + P / 2) / P % 2 ^ (r + 1) with hq
  have hP0 : 0 < P := by positivity
  have hQ : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have hPQ : ((2 ^ ((r + 1) * (n + 1)) : ℕ) : ℤ) = 2 * 2 ^ r * (P : ℤ) := by
    rw [hP]; push_cast; rw [← hQ, ← pow_add]; congr 1; ring
  rw [hPQ] at ht
  have hL1 := le_abs_self L
  have hL2 := neg_abs_le L
  have hc1 := le_abs_self (c n)
  have hc2 := neg_abs_le (c n)
  have hB2 : 2 * (B : ℤ) + 1 ≤ 2 * (2 : ℤ) ^ r := by rw [← hQ]; exact_mod_cast hB
  have hPi : (2 : ℤ) ^ ((r + 1) * n) = (P : ℤ) := by rw [hP]; push_cast; rfl
  rw [hPi] at hL
  rw [hPi] at ht
  have h2P : 2 * (P / 2) ≤ P ∧ P ≤ 2 * (P / 2) + 1 := by omega
  have hdiv : (((x + P / 2) / P : ℕ) : ℤ) = c n - 2 * 2 ^ r * t := by
    rw [Int.natCast_ediv]
    refine ((Int.ediv_emod_unique (r := L + ((P / 2 : ℕ) : ℤ))
      (by exact_mod_cast hP0)).mpr ⟨?_, ?_, ?_⟩).1
    · have hx' : (x : ℤ) = L + c n * ↑P - 2 * 2 ^ r * ↑P * t := by linarith
      push_cast
      rw [hx']
      ring
    · omega
    · omega
  have hqc : (q : ℤ) = c n % (2 * 2 ^ r) := by
    rw [hq, Int.natCast_mod, hdiv]
    push_cast
    rw [hQ, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
  have hbal := balanced (c n) (2 ^ r) q (by positivity) (by linarith) (by linarith) hqc
  have hcast : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * 2 ^ r := by push_cast; exact hQ
  by_cases hq' : q < 2 ^ r
  · have h' : (q : ℤ) < 2 ^ r := by exact_mod_cast hq'
    rw [ite_eq_left hq']
    rw [ite_eq_left h'] at hbal
    exact hbal
  · have h' : ¬ (q : ℤ) < 2 ^ r := by exact_mod_cast hq'
    rw [ite_eq_right hq', hcast]
    rw [ite_eq_right h'] at hbal
    exact hbal

/-! #### `tauSpec` and Euler's series -/

/-- A product of factors `1 - X^(i+1)` with every `i ≥ n` is `1` modulo `X^(n+1)`. -/
theorem X_pow_dvd_prod_sub_one (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, n ≤ i) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ (∏ i ∈ s, (1 - X ^ (i + 1))) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have h2 : (X : ℤ⟦X⟧) ^ (n + 1) ∣ X ^ (a + 1) :=
      pow_dvd_pow _ (by have := hs a (Finset.mem_insert_self a s); omega)
    have : (1 - X ^ (a + 1)) * ∏ i ∈ s, (1 - X ^ (i + 1)) - 1 =
        ((∏ i ∈ s, (1 - X ^ (i + 1))) - 1) - X ^ (a + 1) * ∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧) := by
      ring
    rw [this]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

theorem coeff_mul_eq_of_dvd (n m : ℕ) (hm : m ≤ n) (f g : ℤ⟦X⟧) (hg : X ^ (n + 1) ∣ g - 1) :
    coeff m (f * g) = coeff m f := by
  obtain ⟨h, hh⟩ := hg
  have : f * g = f + X ^ (n + 1) * (f * h) := by
    rw [← mul_left_comm, ← hh]; ring
  have hlt : ¬ n + 1 ≤ m := by omega
  rw [this, map_add, coeff_X_pow_mul']
  simp [hlt]

/-- The coefficients below `X^n` of `∏_{k<n} (1 - X^(k+1))` are those of Euler's series. -/
theorem coeff_prod_range (n m : ℕ) (hm : m < n) :
    coeff m (∏ i ∈ Finset.range n, (1 - X ^ (i + 1)) : ℤ⟦X⟧) = coeff m (pentagonalSeries ℤ) := by
  classical
  obtain ⟨s0, hs0⟩ := eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  have hsub : Finset.range n ⊆ s0 ∪ Finset.range n := Finset.subset_union_right
  rw [← hs0 (s0 ∪ Finset.range n) Finset.subset_union_left, ← Finset.prod_sdiff hsub,
    mul_comm, coeff_mul_eq_of_dvd (n - 1) m (by omega)]
  apply X_pow_dvd_prod_sub_one
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range] at hi
  omega

theorem trunc_prod_range (n : ℕ) :
    trunc n (∏ i ∈ Finset.range n, (1 - X ^ (i + 1)) : ℤ⟦X⟧) = trunc n (pentagonalSeries ℤ) := by
  ext m
  rw [coeff_trunc, coeff_trunc]
  split_ifs with h
  · exact coeff_prod_range n m h
  · rfl

/-- `τ(n)` is the coefficient of `X^n` in `X * E^24`. -/
theorem tauSpec_eq_pentagonal (n : ℕ) :
    tauSpec n = coeff n (X * pentagonalSeries ℤ ^ 24) := by
  cases n with
  | zero => simp [tauSpec]
  | succ m =>
    rw [tauSpec, coeff_succ_X_mul, coeff_succ_X_mul, Finset.prod_pow]
    have h := congrArg (fun p : Polynomial ℤ => p.coeff m)
      ((trunc_trunc_pow (∏ i ∈ Finset.range (m + 1), (1 - X ^ (i + 1)) : ℤ⟦X⟧) (m + 1) 24).symm)
    have h' := congrArg (fun p : Polynomial ℤ => p.coeff m)
      (trunc_trunc_pow (pentagonalSeries ℤ) (m + 1) 24)
    simp only [coeff_trunc, Nat.lt_succ_self, ↓reduceIte] at h h'
    rw [h, trunc_prod_range, h']

/-! #### Assembly -/

theorem fast_eq (N : Nat) (hN : 1 ≤ N) :
    fast N = coeff (N - 1) (pentagonalSeries ℤ ^ 24) := by
  have hJ : N ≤ pq (count N (N + 1) 0) := count_spec N (N + 1) 0
  simp only [fast, Nat.one_shiftLeft]
  generalize count N (N + 1) 0 = J at hJ ⊢
  have hs : 1 ≤ slot J := by unfold slot; omega
  have hB : 2 * J ^ 23 + 1 ≤ 2 ^ slot J := by
    have h1 : J < 2 ^ (Nat.log2 J + 1) := Nat.lt_log2_self
    have h2 : J ^ 23 < (2 ^ (Nat.log2 J + 1)) ^ 23 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [← pow_mul] at h2
    have h3 : 2 ^ slot J = 2 * 2 ^ ((Nat.log2 J + 1) * 23) := by
      rw [slot, ← pow_succ']; ring_nf
    omega
  generalize slot J = s at hs hB ⊢
  set M := 2 ^ (s * N) with hM
  have key : ∀ a b : ℕ, ((a * b &&& (M - 1) : ℕ) : ZMod M) = (a : ZMod M) * b := by
    intro a b
    rw [hM, Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, Nat.cast_mul]
  have hE : (((build s 64 0 J % (M : ℤ)).toNat : ℕ) : ZMod M) = kron s N (pentagonalSeries ℤ) := by
    rw [kron_pent s N J hJ, ← build_root s 64 J]
    have hnn : 0 ≤ build s 64 0 J % (M : ℤ) := Int.emod_nonneg _ (by positivity)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
  apply decode_eq s N _ (J ^ 23) (fun i => coeff i (pentagonalSeries ℤ ^ 24)) hs hN hB
  · intro i hi
    have := bound N J hJ 23 i hi
    push_cast
    exact this
  · rw [← kron_eq_sum s N hN, Nat.cast_mul, key, key, key, key, hE,
      show (24 : ℕ) = 23 + 1 from rfl, kron_pow]
    ring

theorem impl_correct : ∀ n, impl n = tauSpec n := by
  intro n
  cases n with
  | zero => simp [impl, tauSpec]
  | succ m =>
    rw [impl, fast_eq (m + 1) (by omega), tauSpec_eq_pentagonal, coeff_succ_X_mul]
    rfl

end Submission
