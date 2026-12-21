import Spec

/-!
Dirichlet's hyperbola method. With `s = ⌊√n⌋`,

  D(n) = 2 * (n / 1 + n / 2 + ⋯ + n / s) - s * s,

so `impl n` takes about `√n` divisions instead of `n`. Mathlib's
`ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div` turns the specification into
`∑ k ∈ Ioc 0 n, n / k`, and `sum_div_hyperbola` proves the identity by counting
the pairs of positive integers `(k, j)` with `s < k` and `k * j ≤ n` in both orders.

Kernel idioms. Memory, not time, limits the size of `n`: the kernel's memory grows with
every term of the sum, so the loop is shaped to keep that growth small.
- `loop` adds 64 terms per step. They are in a separate constant `blk`, called with the
  partial applications `Nat.div n` and `Nat.add m`.
- `loop`, and `rest` after it, are the head of `impl n`, not an argument of an arithmetic
  operation. The judge's check `impl n = v` then unfolds them one step at a time; measured,
  this needs less memory than evaluating the same loop as an argument.
- The running sum is forced to a numeral at every step: the kernel reduces call-by-name, so
  an unforced sum would build a chain of pending additions.
- The arithmetic is written with `Nat.add`, `Nat.mul`, `Nat.div`, which the kernel
  evaluates on numerals directly, without unfolding the `+`, `*` and `/` instances.
-/

namespace Submission

open Finset

/-- Force `v` to a numeral, then continue with `k v`. -/
theorem force_eq {β : Sort _} (v : Nat) (k : Nat → β) :
    Nat.casesOn (motive := fun _ => β) v (k 0) (fun a => k (Nat.succ a)) = k v := by
  cases v <;> rfl

theorem div_eq' (a b : Nat) : Nat.div a b = a / b := rfl

/-- Split `n / (m + 1) + ⋯ + n / (m + j)` off a sum over `Ioc 0 (m + j)`. -/
theorem sum_Ioc_add (n m j : Nat) :
    ∑ k ∈ Ioc 0 (m + j), n / k = ∑ k ∈ Ioc 0 m, n / k + ∑ i ∈ range j, n / (m + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, sum_Ioc_succ_top (Nat.zero_le _), ih, sum_range_succ,
      show m + 1 + j = m + j + 1 by omega]
    omega

/-- `blk f g = f (g 1) + f (g 2) + ⋯ + f (g 64)`, summed as a balanced tree. -/
def blk (f g : Nat → Nat) : Nat :=
  Nat.add
    (Nat.add
      (Nat.add
        (Nat.add
          (Nat.add (Nat.add (f (g 1)) (f (g 2))) (Nat.add (f (g 3)) (f (g 4))))
          (Nat.add (Nat.add (f (g 5)) (f (g 6))) (Nat.add (f (g 7)) (f (g 8)))))
        (Nat.add
          (Nat.add (Nat.add (f (g 9)) (f (g 10))) (Nat.add (f (g 11)) (f (g 12))))
          (Nat.add (Nat.add (f (g 13)) (f (g 14))) (Nat.add (f (g 15)) (f (g 16))))))
      (Nat.add
        (Nat.add
          (Nat.add (Nat.add (f (g 17)) (f (g 18))) (Nat.add (f (g 19)) (f (g 20))))
          (Nat.add (Nat.add (f (g 21)) (f (g 22))) (Nat.add (f (g 23)) (f (g 24)))))
        (Nat.add
          (Nat.add (Nat.add (f (g 25)) (f (g 26))) (Nat.add (f (g 27)) (f (g 28))))
          (Nat.add (Nat.add (f (g 29)) (f (g 30))) (Nat.add (f (g 31)) (f (g 32)))))))
    (Nat.add
      (Nat.add
        (Nat.add
          (Nat.add (Nat.add (f (g 33)) (f (g 34))) (Nat.add (f (g 35)) (f (g 36))))
          (Nat.add (Nat.add (f (g 37)) (f (g 38))) (Nat.add (f (g 39)) (f (g 40)))))
        (Nat.add
          (Nat.add (Nat.add (f (g 41)) (f (g 42))) (Nat.add (f (g 43)) (f (g 44))))
          (Nat.add (Nat.add (f (g 45)) (f (g 46))) (Nat.add (f (g 47)) (f (g 48))))))
      (Nat.add
        (Nat.add
          (Nat.add (Nat.add (f (g 49)) (f (g 50))) (Nat.add (f (g 51)) (f (g 52))))
          (Nat.add (Nat.add (f (g 53)) (f (g 54))) (Nat.add (f (g 55)) (f (g 56)))))
        (Nat.add
          (Nat.add (Nat.add (f (g 57)) (f (g 58))) (Nat.add (f (g 59)) (f (g 60))))
          (Nat.add (Nat.add (f (g 61)) (f (g 62))) (Nat.add (f (g 63)) (f (g 64)))))))

/-- One block: `blk (Nat.div n) (Nat.add m) = n / (m + 1) + ⋯ + n / (m + 64)`. -/
theorem blk_eq (n m : Nat) :
    blk (Nat.div n) (Nat.add m) + ∑ k ∈ Ioc 0 m, n / k = ∑ k ∈ Ioc 0 (m + 64), n / k := by
  rw [sum_Ioc_add n m 64]
  simp only [blk, sum_range_succ, sum_range_zero, Nat.add_eq, div_eq', Nat.add_assoc,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
  omega

/-- `rest n s r acc = 2 * (acc + n / r + ⋯ + n / 1) - s * s`. -/
def rest (n s : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => Nat.sub (Nat.mul 2 acc) (Nat.mul s s))
    (fun i ih acc =>
      Nat.casesOn (motive := fun _ => Nat) (Nat.add acc (Nat.div n (Nat.succ i)))
        (ih 0) (fun a => ih (Nat.succ a)))

theorem rest_eq (n s r acc : Nat) :
    rest n s r acc = 2 * (acc + ∑ k ∈ Ioc 0 r, n / k) - s * s := by
  induction r generalizing acc with
  | zero =>
    show 2 * acc - s * s = _
    simp
  | succ r ih =>
    show Nat.casesOn (motive := fun _ => Nat) (acc + n / (r + 1))
      (rest n s r 0) (fun a => rest n s r (Nat.succ a)) = _
    rw [force_eq (acc + n / (r + 1)) (rest n s r), ih, sum_Ioc_succ_top (Nat.zero_le r)]
    omega

/-- `loop n s q acc` adds the blocks `n / (m + 1) + ⋯ + n / (m + 64)` for
`m = s % 64 + 64 * i`, `i = q - 1, …, 0`, to `acc`, then finishes with `rest`. -/
def loop (n s : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => rest n s (Nat.mod s 64) acc)
    (fun i ih acc =>
      Nat.casesOn (motive := fun _ => Nat)
        (Nat.add acc (blk (Nat.div n) (Nat.add (Nat.add (Nat.mod s 64) (Nat.mul 64 i)))))
        (ih 0) (fun a => ih (Nat.succ a)))

theorem loop_eq (n s q acc : Nat) :
    loop n s q acc = 2 * (acc + ∑ k ∈ Ioc 0 (s % 64 + 64 * q), n / k) - s * s := by
  induction q generalizing acc with
  | zero => exact rest_eq n s (s % 64) acc
  | succ q ih =>
    show Nat.casesOn (motive := fun _ => Nat)
        (acc + blk (Nat.div n) (Nat.add (s % 64 + 64 * q)))
        (loop n s q 0) (fun a => loop n s q (Nat.succ a)) = _
    rw [force_eq _ (loop n s q), ih, show s % 64 + 64 * (q + 1) = s % 64 + 64 * q + 64 by omega,
      ← blk_eq n (s % 64 + 64 * q)]
    omega

/-- Newton's iteration for `⌊√n⌋`, started above the root, with fuel. -/
def sqrtIter (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun _ loop x =>
      let y := Nat.div (Nat.add x (Nat.div n x)) 2
      Bool.casesOn (motive := fun _ => Nat) (Nat.blt y x) x (loop y))

/-- `s` if `s = ⌊√n⌋`, which is checked; otherwise `Nat.sqrt n` (well-founded recursion,
slow in the kernel; `isqrt` does not fall back to it on the inputs of the test ranges). -/
def checkSqrt (n s : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat)
    (Nat.ble (Nat.mul s s) n && Nat.blt n (Nat.mul (Nat.succ s) (Nat.succ s))) (Nat.sqrt n) s

theorem checkSqrt_spec (n s : Nat) :
    checkSqrt n s * checkSqrt n s ≤ n ∧ n < (checkSqrt n s + 1) * (checkSqrt n s + 1) := by
  unfold checkSqrt
  cases h : (Nat.ble (Nat.mul s s) n && Nat.blt n (Nat.mul (Nat.succ s) (Nat.succ s)))
  · exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact h

/-- `⌊√n⌋`: 64 steps of Newton's iteration from `2 ^ (log₂ n / 2 + 1)`, then checked. -/
def isqrt (n : Nat) : Nat :=
  checkSqrt n (sqrtIter n 64 (Nat.shiftLeft 1 (Nat.add (Nat.div (Nat.log2 n) 2) 1)))

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) :=
  checkSqrt_spec n _

/-- Dirichlet's hyperbola identity for `s = ⌊√n⌋`. -/
theorem sum_div_hyperbola (n s : Nat) (hs : s * s ≤ n) (hs' : n < (s + 1) * (s + 1)) :
    ∑ k ∈ Ioc 0 n, n / k + s * s = 2 * ∑ k ∈ Ioc 0 s, n / k := by
  have hsn : s ≤ n := le_trans (Nat.le_mul_self s) hs
  rw [← sum_Ioc_consecutive _ (Nat.zero_le s) hsn]
  suffices h : ∑ k ∈ Ioc s n, n / k + s * s = ∑ k ∈ Ioc 0 s, n / k by omega
  -- For `s < k`, `n / k ≤ s`: the `j ≤ n / k` all lie in `Ioc 0 s`.
  have h1 : ∀ k ∈ Ioc s n, n / k = #{j ∈ Ioc 0 s | j * k ≤ n} := by
    intro k hk
    rw [mem_Ioc] at hk
    have hk0 : 0 < k := by omega
    have e : {j ∈ Ioc 0 s | j * k ≤ n} = Ioc 0 (n / k) := by
      ext j
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hj0, -⟩, hjk⟩
        exact ⟨hj0, (Nat.le_div_iff_mul_le hk0).2 hjk⟩
      · rintro ⟨hj0, hjk⟩
        have hjk' := (Nat.le_div_iff_mul_le hk0).1 hjk
        refine ⟨⟨hj0, ?_⟩, hjk'⟩
        by_contra hjs
        have : (s + 1) * (s + 1) ≤ j * k := Nat.mul_le_mul (by omega) (by omega)
        omega
    rw [e, Nat.card_Ioc, Nat.sub_zero]
  -- For `j ≤ s`, the `k` in `Ioc s n` with `j * k ≤ n` are `Ioc s (n / j)`.
  have h2 : ∀ j ∈ Ioc 0 s, #{k ∈ Ioc s n | j * k ≤ n} = n / j - s := by
    intro j hj
    rw [mem_Ioc] at hj
    have e : {k ∈ Ioc s n | j * k ≤ n} = Ioc s (n / j) := by
      ext k
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hsk, -⟩, hjk⟩
        exact ⟨hsk, (Nat.le_div_iff_mul_le hj.1).2 (by rw [Nat.mul_comm]; exact hjk)⟩
      · rintro ⟨hsk, hkj⟩
        have hkj' := (Nat.le_div_iff_mul_le hj.1).1 hkj
        exact ⟨⟨hsk, le_trans hkj (Nat.div_le_self n j)⟩, by rw [Nat.mul_comm]; exact hkj'⟩
    rw [e, Nat.card_Ioc]
  have h3 : ∀ j ∈ Ioc 0 s, s ≤ n / j := by
    intro j hj
    rw [mem_Ioc] at hj
    rw [Nat.le_div_iff_mul_le hj.1]
    exact le_trans (Nat.mul_le_mul_left s hj.2) hs
  calc ∑ k ∈ Ioc s n, n / k + s * s
      = ∑ k ∈ Ioc s n, ∑ j ∈ Ioc 0 s, (if j * k ≤ n then 1 else 0) + s * s := by
        rw [sum_congr rfl (fun k hk => by rw [h1 k hk, card_filter])]
    _ = ∑ j ∈ Ioc 0 s, ∑ k ∈ Ioc s n, (if j * k ≤ n then 1 else 0) + s * s := by
        rw [sum_comm]
    _ = ∑ j ∈ Ioc 0 s, (n / j - s) + ∑ j ∈ Ioc 0 s, s := by
        rw [sum_congr rfl (fun j hj => by rw [← card_filter, h2 j hj]), sum_const,
          Nat.card_Ioc, smul_eq_mul, Nat.sub_zero]
    _ = ∑ j ∈ Ioc 0 s, n / j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun j hj => Nat.sub_add_cancel (h3 j hj))

/-- `D(n) = 2 * (n / 1 + ⋯ + n / s) - s * s` with `s = ⌊√n⌋`. -/
def impl (n : Nat) : Nat :=
  (fun s => loop n s (Nat.div s 64) 0) (isqrt n)

theorem impl_correct : ∀ n, impl n = divisorSumSpec n := by
  intro n
  obtain ⟨h1, h2⟩ := isqrt_spec n
  have key := sum_div_hyperbola n (isqrt n) h1 h2
  rw [divisorSumSpec, ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div]
  show loop n (isqrt n) (isqrt n / 64) 0 = _
  rw [loop_eq, Nat.mod_add_div, Nat.zero_add]
  omega

end Submission
