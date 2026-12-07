# Lean Kernel Challenge: Problem Suggestions

Anyone can suggest a problem for the Lean Kernel Challenge. A suggestion is
either a **computation problem** or a **proof problem**: say which, and write it
in the form below. Post it in the
[SAIR Foundation Zulip community](https://zulip.sair.foundation/). Suggestions are
open from December 11, 2026 to January 5, 2027. The organizers choose which
suggestions become problems.

## Computation problem

The organizers fix a Lean specification `spec : Nat → Output`. Participants
submit an implementation `impl` and a proof `impl_correct : ∀ n, impl n = spec n`.
The score is the kernel's instruction count for computing `impl n` on the test
inputs. A good problem has a short specification and room for better algorithms
and representations.

```markdown
# <Title>

- **Kind:** Computation
- **Area:** <one or more areas>

### Description

<What is computed and why it is interesting.>

### Lean specification

<`spec : Nat → Output` in Lean 4, if you have one: total, and reducible by the
kernel on every input. Name any library it imports, with the version.>

### References

<Known algorithms and implementations, with links.>
```

## Proof problem

The organizers fix a Lean statement `Statement : Prop`. Participants submit a
proof `main : Statement`. The score is the kernel's instruction count for
checking the proof. A good problem is a known theorem with a precise statement.

```markdown
# <Title>

- **Kind:** Proof
- **Area:** <one or more areas>

### Description

<The theorem, stated precisely, and why it is interesting.>

### Lean statement

<`def Statement : Prop` in Lean 4, if you have one. If a Lean library already
states the theorem, name the library, file, theorem and version, and copy its
statement unchanged.>

### References

<Existing formal proofs, papers and expositions, with links.>
```
