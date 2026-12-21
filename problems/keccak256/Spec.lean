/-!
# Lean Kernel Challenge problem `keccak256` — SPEC (trusted, locked)

The Keccak-256 hash chain on packed inputs.  The high bits of `n` select the
chain length and the low 32 bits select an initial digest, so independently
seeded instances can be evaluated at each chain length.  Each step applies full
Keccak-256 to the 32-byte previous digest (one padded block); the result is the
final digest's 32 bytes as a big-endian natural number.  Constants and
structure follow FIPS 202 and the Keccak reference exactly (Keccak-f[1600],
rate 1088, capacity 512), with the original Keccak padding used by Ethereum:
domain byte `0x01`, not SHA3-256's `0x06`.

The spec is deliberately naive: one 64-bit lane per `Nat`, the state a
`List Nat` of 25 lanes read with `List.getD`, and one function per step
θ, ρ, π, χ, ι, each rebuilding the whole list, so every lane operation is a
separate kernel reduction step. The chain is inherently sequential — there is
no logarithmic shortcut — so submissions win on kernel-fu: cheaper state
representations (e.g. packing lanes or the whole state into a single `Nat` and
exploiting the kernel's GMP-accelerated big-`Nat` bitwise ops), fused round
functions, or specializing the fixed padding of the single absorbed block.

For an input `n`, `n >>> 32` is the number of chain steps and
`n &&& 0xffffffff` is the instance seed.
-/

/-- All lane values are kept `< 2^64` by masking with this constant. -/
def w64 : Nat := 0xFFFFFFFFFFFFFFFF

/-- Seed words are kept `< 2^32` by masking with this constant. -/
def w32 : Nat := 0xFFFFFFFF

/-- Left-rotation of a 64-bit lane by `n` positions, for `0 ≤ n ≤ 64` (the hash
uses only such counts). -/
def rotl64 (x n : Nat) : Nat := ((x <<< n) ||| (x >>> (64 - n))) &&& w64

/-- A 32-byte digest as four 64-bit lanes; lane `i` holds bytes `8i … 8i+7`
little-endian (byte `8i` is its least significant byte). -/
structure Digest where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- Round constants RC for ι (FIPS 202 §3.2.5, Keccak-f[1600], 24 rounds). -/
def RC : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets for ρ, indexed by `x + 5 * y` (FIPS 202 §3.2.2, Table 2, mod 64). -/
def rhoOffsets : List Nat := [
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14]

/-- Lane `(x, y)` of a 25-lane state; lane `(x, y)` sits at index `x + 5 * y`. -/
def lane (s : List Nat) (x y : Nat) : Nat := s.getD (x + 5 * y) 0

/-- The 25-lane state whose lane `(x, y)` is `f x y`. -/
def build (f : Nat → Nat → Nat) : List Nat :=
  (List.range 25).map fun i => f (i % 5) (i / 5)

/-- θ: XOR each lane with the parities of two neighbouring columns. -/
def theta (s : List Nat) : List Nat :=
  let c := fun x => lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^ lane s x 4
  build fun x y => lane s x y ^^^ c ((x + 4) % 5) ^^^ rotl64 (c ((x + 1) % 5)) 1

/-- ρ: rotate each lane by its fixed offset. -/
def rho (s : List Nat) : List Nat :=
  build fun x y => rotl64 (lane s x y) (rhoOffsets.getD (x + 5 * y) 0)

/-- π: lane `(x, y)` takes lane `(x + 3y mod 5, x)`. -/
def pi (s : List Nat) : List Nat :=
  build fun x y => lane s ((x + 3 * y) % 5) x

/-- χ: the only nonlinear step; `x ^^^ w64` is 64-bit complement. -/
def chi (s : List Nat) : List Nat :=
  build fun x y => lane s x y ^^^ ((lane s ((x + 1) % 5) y ^^^ w64) &&& lane s ((x + 2) % 5) y)

/-- ι: XOR the round constant into lane `(0, 0)`, the head of the list. -/
def iota (rc : Nat) : List Nat → List Nat
  | [] => []
  | l :: rest => (l ^^^ rc) :: rest

/-- One Keccak-f[1600] round `ι ∘ χ ∘ π ∘ ρ ∘ θ`. -/
def round (s : List Nat) (rc : Nat) : List Nat :=
  iota rc (chi (pi (rho (theta s))))

def rounds : List Nat → List Nat → List Nat
  | [], s => s
  | rc :: rest, s => rounds rest (round s rc)

/-- Keccak-f[1600]: the 24 rounds. -/
def keccakF (s : List Nat) : List Nat := rounds RC s

/-- The all-zero initial sponge state. -/
def zeroState : List Nat := List.replicate 25 0

/-- XOR a block of rate lanes into the state (lanes past the block are kept). -/
def absorb (s block : List Nat) : List Nat :=
  build fun x y => lane s x y ^^^ block.getD (x + 5 * y) 0

/-- Keccak-256 of a 32-byte message given as 4 little-endian lanes. The padded
message is exactly one 136-byte block (17 lanes, rate 1088 bits): the 4 lanes,
the domain byte `0x01` (byte 32, lane 4), eleven zero lanes, and the final bit
`0x80` in byte 135 (lane 16 = `0x8000000000000000`). The digest is the first
4 lanes of the permuted state. -/
def keccak256step (d : Digest) : Digest :=
  let s := keccakF (absorb zeroState
    [d.a, d.b, d.c, d.d, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000])
  ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩

/-- Iterate a digest step.  Keeping the step explicit preserves the hash-chain
semantics while allowing a proved-equal step to reuse the same iteration. -/
def iterDigest (step : Digest → Digest) : Nat → Digest → Digest
  | 0, d => d
  | t + 1, d => iterDigest step t (step d)

def iterKeccak : Nat → Digest → Digest := iterDigest keccak256step

/-- The 8 bytes of a lane, least significant first. -/
def laneBytes (x : Nat) : List Nat :=
  (List.range 8).map fun k => (x >>> (8 * k)) &&& 0xFF

/-- The lane holding 8 bytes, the first byte least significant. -/
def bytesLane (bs : List Nat) : Nat :=
  bs.foldr (fun byte acc => acc * 256 + byte) 0

/-- The 4 bytes of a 32-bit word, most significant first. -/
def wordBytes (w : Nat) : List Nat :=
  [(w >>> 24) &&& 0xFF, (w >>> 16) &&& 0xFF, (w >>> 8) &&& 0xFF, w &&& 0xFF]

/-- The digest bytes `0 … 31` as a big-endian natural number. -/
def encodeDigest (d : Digest) : Nat :=
  (laneBytes d.a ++ laneBytes d.b ++ laneBytes d.c ++ laneBytes d.d).foldl
    (fun acc byte => acc * 256 + byte) 0

/-- Decode the public scaling coordinate from a packed judge input. -/
def keccak256Steps (n : Nat) : Nat := n >>> 32

/-- Decode the seed-specific 32-bit instance coordinate. -/
def keccak256Seed (n : Nat) : Nat := n &&& w32

/-- A 32-bit linear-congruential step used only to expand an instance seed.
It is not part of Keccak-256 and is deliberately kept separate from `keccak256step`. -/
def seedStep32 (x : Nat) : Nat := (1664525 * x + 1013904223) &&& w32

/-- Expand a 32-bit seed into the initial 32-byte digest: eight words, each
written as 4 big-endian bytes, the 32 bytes then read as 4 little-endian lanes. -/
def seedDigest (seed : Nat) : Digest :=
  let a := seedStep32 (seed &&& w32)
  let b := seedStep32 a
  let c := seedStep32 b
  let d := seedStep32 c
  let e := seedStep32 d
  let f := seedStep32 e
  let g := seedStep32 f
  let h := seedStep32 g
  ⟨bytesLane (wordBytes a ++ wordBytes b), bytesLane (wordBytes c ++ wordBytes d),
   bytesLane (wordBytes e ++ wordBytes f), bytesLane (wordBytes g ++ wordBytes h)⟩

/-- Parametric spec: the seed-specific Keccak-256 chain encoded by `n`. -/
def keccak256Spec (n : Nat) : Nat :=
  encodeDigest (iterKeccak (keccak256Steps n) (seedDigest (keccak256Seed n)))
