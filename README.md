# FiniteDMC — the coding theorem for finite discrete memoryless channels

A Lean 4 / Mathlib formalization of the channel coding theorem for **finite
discrete memoryless channels**: finite input and output alphabets, average
block-error probability, achievability strictly below capacity, and the weak
converse.

Explicitly **out of scope**: general or continuous channels, Shannon–Hartley,
zero-error capacity, and the strong converse. None of those belong in this
repository unless a separate, later decision says otherwise.

## Status

**The coding theorem is proved**, in both directions. `lake build` succeeds with
no `sorry` and no warnings, and both top-level theorems depend only on the three
standard Mathlib axioms:

```
'FiniteDMC.coding_achievability' : [propext, Classical.choice, Quot.sound]
'FiniteDMC.weak_converse'        : [propext, Classical.choice, Quot.sound]
```

Notably, the development needs **no measure theory** — everything is `Finset`
sums over finite types, including the law of large numbers. Mathlib has no
discrete Shannon entropy, so that layer is built here from `Real.log_le_sub_one_of_pos`
alone, with no appeal to Jensen or convexity.

**No convention is settled.** The short paper for the information-theory
reviewer — both theorems in ordinary notation, the spine of the proof, and the
definitional choices that need a decision — is
[`paper/review.pdf`](paper/review.pdf) (7 pp., typeset) or
[`REVIEW.md`](REVIEW.md) (same content, Markdown). Start there.

For the supporting detail: [`GOAL.md`](GOAL.md) records the statements and the
twelve draft conventions, [`DOSSIER.md`](DOSSIER.md) is the evidence base with
every claim traced to a build result or source read, and
[`HARD-PARTS.md`](HARD-PARTS.md) keeps the record of the two hard obligations and
the junk-value defect found while discharging them.

## Layout

| file | contents |
|------|----------|
| `FiniteDMC/Statement.lean` | the definitions the two theorems are stated in (entropy, mutual information, `DMC`, capacity, `BlockCode`, rate, average error), repeated verbatim in `Challenge.lean` |
| `FiniteDMC/Entropy.lean` | Shannon entropy, conditional entropy, mutual information on a `Fintype` (Mathlib has none of these) |
| `FiniteDMC/EntropyBounds.lean` | non-negativity, Gibbs' inequality, the maximum-entropy bound |
| `FiniteDMC/Channel.lean` | `DMC`, the memoryless `n`-fold extension, mutual information across a channel, capacity as a supremum |
| `FiniteDMC/Code.lean` | `BlockCode`, rate, conditional and average error, the induced joint laws |
| `FiniteDMC/RandomCoding.lean` | `PMF.pi`, the information density, and the decomposition of achievability |
| `FiniteDMC/Achievability.lean` | the direct theorem |
| `FiniteDMC/Converse.lean` | the one-shot Fano bound and the weak converse |
| `FiniteDMC/Sanity.lean` | closed, `sorry`-free checks that the conventions are what they claim |

## Palomar statement files

`Challenge.lean` repeats [`FiniteDMC/Statement.lean`](FiniteDMC/Statement.lean) verbatim and
states `coding_achievability`, `weak_converse` and `weak_converse_limsup`; `Solution.lean` imports
the development. To check the pair the way the Palomar registry does (Linux, with `bwrap`):

```bash
./scripts/verify-comparator.sh
```

## Building

```sh
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
```

Toolchain: Lean 4.36.0, Mathlib v4.36.0.
