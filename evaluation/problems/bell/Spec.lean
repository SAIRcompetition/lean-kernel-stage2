import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lean Kernel Challenge problem `bell` — SPEC (trusted, locked)

The Bell number `B(m)`, the number of partitions of an `m`-element set, modulo `p`.
Both numbers come from one input `n`:

  p = n >>> 64,   m = n &&& (2^64 - 1),   that is,   n = p * 2^64 + m  with  m < 2^64.

The Bell number is Mathlib's `Nat.bell` (`Mathlib/Combinatorics/Enumerative/Bell.lean`),
defined by the recurrence `B(m + 1) = ∑ i ≤ m, choose m i * B(m - i)`. The answer is
`Nat.bell m % p` for every `n`: Lean's `%` gives `B(m)` itself when `p = 0`, and the
specification makes no assumption that `p` is prime.

For a prime `p`, Touchard's congruence `B(k + p) ≡ B(k) + B(k + 1) (mod p)` reduces
`B(m) mod p` to `x^m mod (x^p - x - 1)` over `ZMod p` and the first `p` Bell numbers.

The second import is not used here. It makes polynomials, `ZMod p` and Fermat's little
theorem available to submissions, whose imports are limited to the import closure of
this file.
-/

/-- `Nat.bell m % p` for the input `n = p * 2^64 + m`, `m < 2^64`. -/
def bellSpec (n : Nat) : Nat :=
  Nat.bell (n &&& 0xFFFFFFFFFFFFFFFF) % (n >>> 64)
