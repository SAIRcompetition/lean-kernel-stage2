/-!
# Lean Kernel Challenge problem `shannon` — SPEC (trusted, locked)

Shannon's perfect secrecy theorem (Shannon 1949; Katz–Lindell, *Introduction
to Modern Cryptography*, Chapter 2): for an encryption scheme whose key,
message and ciphertext spaces all have the same size `N`, perfect secrecy holds
if and only if

1. every key is chosen with the same probability `1/N`, and
2. for every message `m` and every ciphertext `c` there is exactly one key `k`
   with `Enc_k(m) = c`.

The statement is general: it quantifies over every size `N`, every
deterministic encryption function and every key distribution. Nothing is
computed on a fixed instance, so there is no brute-force check; submissions
win by finding a proof that is cheap for the kernel to check.

Keys, messages and ciphertexts are all `Fin N`. Encryption is a function
`enc : Fin N → Fin N → Fin N` (key, message ↦ ciphertext). The key
distribution is given by natural-number weights `w : Fin N → Nat`: key `k` is
chosen with probability `w k / Σ_k w k`, where the total weight must be
positive. Decryption is possible exactly when each `enc k` is injective.
-/

/-- `sumFin N f = f 0 + f 1 + ⋯ + f (N-1)`, by structural recursion on `N`
(the first `N` terms, then the last one). -/
def sumFin : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => sumFin N (fun i => f i.castSucc) + f (Fin.last N)

/-- `mass enc w m c = Σ_k (if enc k m = c then w k else 0)`: the total weight of
the keys that encrypt `m` to `c`. Divided by the total weight `sumFin N w`, it is
the probability `Pr[Enc_K(m) = c]` when the key `K` is drawn with probability
`w k / sumFin N w`. -/
def mass {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat) (m c : Fin N) : Nat :=
  sumFin N (fun k => if enc k m = c then w k else 0)

/-- Perfect secrecy, in Katz–Lindell's equivalent formulation: for all messages
`m, m'` and every ciphertext `c`, `Pr[Enc_K(m) = c] = Pr[Enc_K(m') = c]`, i.e.
the ciphertext distribution does not depend on the message. (The common
denominator `sumFin N w` cancels, so the unnormalized masses are compared.)
Katz–Lindell (Chapter 2) show this is equivalent to Shannon's definition: for every
distribution of the message `M` (independent of the key) and all `m, c` with
`Pr[C = c] > 0`, `Pr[M = m | C = c] = Pr[M = m]`. -/
def PerfectlySecret {N : Nat} (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat) : Prop :=
  ∀ m m' c, mass enc w m c = mass enc w m' c

/-- **Shannon's theorem.** For every size `N`, every encryption function
`enc : Fin N → Fin N → Fin N` (key, message ↦ ciphertext) and every key
weighting `w : Fin N → Nat`, if

* each `enc k` is injective (every ciphertext decrypts uniquely under its key), and
* the total key weight is positive (so `w` defines a probability distribution),

then the scheme is perfectly secret if and only if

1. all keys have the same weight, i.e. every key has probability `1/N`, and
2. for every message `m` and ciphertext `c` there is a unique key `k` with
   `enc k m = c` (`∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k`).

This is Shannon's theorem as in Katz–Lindell (Chapter 2) with
`|K| = |M| = |C| = N`, deterministic encryption, and rational key probabilities.
Keys of weight zero, and ciphertexts with zero probability for a particular
message, are allowed in the hypotheses; under perfect secrecy the theorem shows
that neither occurs. -/
def Statement : Prop :=
  ∀ (N : Nat) (enc : Fin N → Fin N → Fin N) (w : Fin N → Nat),
    (∀ k m m', enc k m = enc k m' → m = m') →
    0 < sumFin N w →
    (PerfectlySecret enc w ↔
      (∀ k k', w k = w k') ∧
      ∀ m c, ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k)
