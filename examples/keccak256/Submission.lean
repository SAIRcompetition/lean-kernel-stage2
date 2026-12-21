import Spec

/-!
Baseline: keep the 25-lane state in a structure and fuse θ, ρ, π, χ and ι
into one round over named lanes.  Unlike the trusted specification, the
evaluated path never builds, walks, or indexes a list of lanes inside the
permutation.
-/

namespace Submission

/-- The 25 lanes; field `a{x + 5 * y}` is lane `(x, y)`. -/
structure State where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat
  a19 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  a23 : Nat
  a24 : Nat

def State.toList (s : State) : List Nat :=
  [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9,
   s.a10, s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19,
   s.a20, s.a21, s.a22, s.a23, s.a24]

def State.ofList (l : List Nat) : State :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0,
   l.getD 5 0, l.getD 6 0, l.getD 7 0, l.getD 8 0, l.getD 9 0,
   l.getD 10 0, l.getD 11 0, l.getD 12 0, l.getD 13 0, l.getD 14 0,
   l.getD 15 0, l.getD 16 0, l.getD 17 0, l.getD 18 0, l.getD 19 0,
   l.getD 20 0, l.getD 21 0, l.getD 22 0, l.getD 23 0, l.getD 24 0⟩

/-- One round `ι ∘ χ ∘ π ∘ ρ ∘ θ` on named lanes, with the specification's
lane formulas. -/
def fastRound (s : State) (rc : Nat) : State :=
  -- θ: column parities, then each lane XORs two neighbouring parities
  let c0 := s.a0 ^^^ s.a5 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a1 ^^^ s.a6 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a2 ^^^ s.a7 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a3 ^^^ s.a8 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a4 ^^^ s.a9 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let t0 := s.a0 ^^^ c4 ^^^ rotl64 c1 1
  let t1 := s.a1 ^^^ c0 ^^^ rotl64 c2 1
  let t2 := s.a2 ^^^ c1 ^^^ rotl64 c3 1
  let t3 := s.a3 ^^^ c2 ^^^ rotl64 c4 1
  let t4 := s.a4 ^^^ c3 ^^^ rotl64 c0 1
  let t5 := s.a5 ^^^ c4 ^^^ rotl64 c1 1
  let t6 := s.a6 ^^^ c0 ^^^ rotl64 c2 1
  let t7 := s.a7 ^^^ c1 ^^^ rotl64 c3 1
  let t8 := s.a8 ^^^ c2 ^^^ rotl64 c4 1
  let t9 := s.a9 ^^^ c3 ^^^ rotl64 c0 1
  let t10 := s.a10 ^^^ c4 ^^^ rotl64 c1 1
  let t11 := s.a11 ^^^ c0 ^^^ rotl64 c2 1
  let t12 := s.a12 ^^^ c1 ^^^ rotl64 c3 1
  let t13 := s.a13 ^^^ c2 ^^^ rotl64 c4 1
  let t14 := s.a14 ^^^ c3 ^^^ rotl64 c0 1
  let t15 := s.a15 ^^^ c4 ^^^ rotl64 c1 1
  let t16 := s.a16 ^^^ c0 ^^^ rotl64 c2 1
  let t17 := s.a17 ^^^ c1 ^^^ rotl64 c3 1
  let t18 := s.a18 ^^^ c2 ^^^ rotl64 c4 1
  let t19 := s.a19 ^^^ c3 ^^^ rotl64 c0 1
  let t20 := s.a20 ^^^ c4 ^^^ rotl64 c1 1
  let t21 := s.a21 ^^^ c0 ^^^ rotl64 c2 1
  let t22 := s.a22 ^^^ c1 ^^^ rotl64 c3 1
  let t23 := s.a23 ^^^ c2 ^^^ rotl64 c4 1
  let t24 := s.a24 ^^^ c3 ^^^ rotl64 c0 1
  -- ρ and π: lane (x, y) takes lane (x + 3y mod 5, x), rotated by its offset
  let p0 := rotl64 t0 0
  let p1 := rotl64 t6 44
  let p2 := rotl64 t12 43
  let p3 := rotl64 t18 21
  let p4 := rotl64 t24 14
  let p5 := rotl64 t3 28
  let p6 := rotl64 t9 20
  let p7 := rotl64 t10 3
  let p8 := rotl64 t16 45
  let p9 := rotl64 t22 61
  let p10 := rotl64 t1 1
  let p11 := rotl64 t7 6
  let p12 := rotl64 t13 25
  let p13 := rotl64 t19 8
  let p14 := rotl64 t20 18
  let p15 := rotl64 t4 27
  let p16 := rotl64 t5 36
  let p17 := rotl64 t11 10
  let p18 := rotl64 t17 15
  let p19 := rotl64 t23 56
  let p20 := rotl64 t2 62
  let p21 := rotl64 t8 55
  let p22 := rotl64 t14 39
  let p23 := rotl64 t15 41
  let p24 := rotl64 t21 2
  -- χ, and ι on lane (0, 0)
  ⟨(p0 ^^^ ((p1 ^^^ w64) &&& p2)) ^^^ rc,
   p1 ^^^ ((p2 ^^^ w64) &&& p3),
   p2 ^^^ ((p3 ^^^ w64) &&& p4),
   p3 ^^^ ((p4 ^^^ w64) &&& p0),
   p4 ^^^ ((p0 ^^^ w64) &&& p1),
   p5 ^^^ ((p6 ^^^ w64) &&& p7),
   p6 ^^^ ((p7 ^^^ w64) &&& p8),
   p7 ^^^ ((p8 ^^^ w64) &&& p9),
   p8 ^^^ ((p9 ^^^ w64) &&& p5),
   p9 ^^^ ((p5 ^^^ w64) &&& p6),
   p10 ^^^ ((p11 ^^^ w64) &&& p12),
   p11 ^^^ ((p12 ^^^ w64) &&& p13),
   p12 ^^^ ((p13 ^^^ w64) &&& p14),
   p13 ^^^ ((p14 ^^^ w64) &&& p10),
   p14 ^^^ ((p10 ^^^ w64) &&& p11),
   p15 ^^^ ((p16 ^^^ w64) &&& p17),
   p16 ^^^ ((p17 ^^^ w64) &&& p18),
   p17 ^^^ ((p18 ^^^ w64) &&& p19),
   p18 ^^^ ((p19 ^^^ w64) &&& p15),
   p19 ^^^ ((p15 ^^^ w64) &&& p16),
   p20 ^^^ ((p21 ^^^ w64) &&& p22),
   p21 ^^^ ((p22 ^^^ w64) &&& p23),
   p22 ^^^ ((p23 ^^^ w64) &&& p24),
   p23 ^^^ ((p24 ^^^ w64) &&& p20),
   p24 ^^^ ((p20 ^^^ w64) &&& p21)⟩

def fastRounds : List Nat → State → State
  | [], s => s
  | rc :: rest, s => fastRounds rest (fastRound s rc)

def fastStep (d : Digest) : Digest :=
  let s := fastRounds RC (State.ofList (absorb zeroState
    [d.a, d.b, d.c, d.d, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000]))
  ⟨s.a0, s.a1, s.a2, s.a3⟩

theorem round_eq (s : State) (rc : Nat) :
    (fastRound s rc).toList = round s.toList rc := by
  rfl

theorem rounds_eq : ∀ (rcs : List Nat) (s : State),
    (fastRounds rcs s).toList = rounds rcs s.toList
  | [], _ => rfl
  | rc :: rest, s => by
      rw [fastRounds, rounds, ← round_eq, rounds_eq rest]

theorem ofList_absorb (block : List Nat) :
    (State.ofList (absorb zeroState block)).toList = absorb zeroState block := by
  rfl

theorem fastStep_correct (d : Digest) : fastStep d = keccak256step d := by
  unfold fastStep keccak256step keccakF
  rw [← ofList_absorb, ← rounds_eq]
  rfl

theorem fastStep_fun : fastStep = keccak256step :=
  funext fastStep_correct

def impl (n : Nat) : Nat :=
  encodeDigest
    (iterDigest fastStep (keccak256Steps n) (seedDigest (keccak256Seed n)))

theorem impl_correct : ∀ n, impl n = keccak256Spec n := fun n =>
  congrArg
    (fun step => encodeDigest
      (iterDigest step (keccak256Steps n) (seedDigest (keccak256Seed n))))
    fastStep_fun

end Submission
