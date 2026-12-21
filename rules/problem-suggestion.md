# Lean Kernel Challenge: Problem Suggestions

Anyone can suggest a problem for the Lean Kernel Challenge. A suggestion is
either a **computation problem** or a **proof problem**: say which, and write it
in the form below. Submit it on the
[SAIR Competition Platform](https://competition.sair.foundation/). Suggestions are
open from December 21, 2026 to January 15, 2027. The organizers choose which
suggestions become community problems and publish them by January 20, 2027;
submissions for them open on that day.

## Computation problem

The organizers fix a Lean specification `spec : Nat → Output`. Participants
submit an implementation `impl` and a proof `impl_correct : ∀ n, impl n = spec n`.
The score is the kernel's instruction count for computing `impl n` on the test
inputs.

```markdown
# <Title>

- **Kind:** Computation
- **Area:** <optional: Algebra, Geometry, Number Theory, Analysis, Combinatorics,
  Computation/Applied Math, Cryptography, Other>
- **Proposer:** <optional>
- **Proposer affiliation:** <optional>

### Description

<What is computed and why it is interesting.>

### Lean specification

<`spec : Nat → Output` in Lean 4, if you have one.>

### Suggested input size

<The range of `n` for the test inputs, for example `10^6` to `10^8`.>

### References

<Known algorithms and implementations, with links.>
```

## Proof problem

The organizers fix a Lean statement `Statement : Prop`. Participants submit a
proof `main : Statement`. The score is the kernel's instruction count for
checking the proof.

```markdown
# <Title>

- **Kind:** Proof
- **Area:** <optional: Algebra, Geometry, Number Theory, Analysis, Combinatorics,
  Computation/Applied Math, Cryptography, Other>
- **Proposer:** <optional>
- **Proposer affiliation:** <optional>

### Description

<The theorem, stated precisely, and why it is interesting.>

### Lean statement

<`def Statement : Prop` in Lean 4, if you have one.>

### References

<Existing formal proofs, papers and expositions, with links.>
```
