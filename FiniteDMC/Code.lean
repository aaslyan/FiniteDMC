/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan, Ashot N. Harutyunyan
-/
module

public import FiniteDMC.Channel
public import Mathlib.Probability.Distributions.Uniform

/-!
# Fixed-length block codes for a finite DMC

A block code of length `n` is a message set together with a deterministic encoder and a
deterministic decoder.

## Main definitions

* `FiniteDMC.BlockCode X Y n` : a fixed-length block code, with `c.card` messages.
* `FiniteDMC.BlockCode.rate c` : `log₂ c.card / n`, in bits per channel use.
* `FiniteDMC.BlockCode.condError c W m` : the probability of a decoding error given message `m`.
* `FiniteDMC.BlockCode.avgError c W` : the average (over uniform messages) error probability.
* `FiniteDMC.BlockCode.messageDist c` : the uniform distribution on messages.
* `FiniteDMC.BlockCode.msgOutJoint c W` : the joint law of `(message, output block)`.
* `FiniteDMC.BlockCode.inOutJoint c W` : the joint law of `(input block, output block)`.

## Implementation notes

* **The message set is `Fin c.card`, not an abstract `Fintype`.**  Every asymptotic statement in
  this development compares a *natural number* of messages against a *real* `2 ^ (n * R)`; keeping
  the message count as a bare `ℕ` field means that comparison is stated one way, in one place,
  rather than mediated by `Fintype.card` at each use.  See `GOAL.md` (decision D-8).
* **A code does not mention the channel.**  `BlockCode X Y n` depends only on the alphabets, which
  is what a code actually is; the channel enters only through `condError` / `avgError`.  See
  `GOAL.md` (decision D-9).
* **Error probability is a `Finset` sum, not a measure.**  Everything in sight is a `Fintype`, so
  `∑ y, if decode y = m then 0 else Wⁿ y` avoids dragging in `PMF.toMeasure`.
-/

@[expose] public section

namespace FiniteDMC

open Finset
open scoped ENNReal

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

namespace BlockCode

variable (c : BlockCode X Y n) (W : DMC X Y)

/-- The message set of a block code is nonempty. -/
theorem nonempty_fin : Nonempty (Fin c.card) := ⟨⟨0, c.card_pos⟩⟩

/-- The uniform distribution on the message set. -/
noncomputable def messageDist : PMF (Fin c.card) :=
  haveI := c.nonempty_fin
  FiniteDMC.uniformPMF (Fin c.card)

/-- The channel from messages to output blocks induced by a code: encode, then transmit.

Presenting the code this way lets the whole joint-law and mutual-information API for `DMC` be
reused verbatim on the message-to-output link. -/
noncomputable def codeChannel : DMC (Fin c.card) (Fin n → Y) where
  transition m := (W.power n).transition (c.encode m)

@[simp]
theorem codeChannel_transition (m : Fin c.card) :
    (c.codeChannel W).transition m = (W.power n).transition (c.encode m) := rfl

/-- The joint law of the transmitted message and the received block, the message being uniform. -/
noncomputable def msgOutJoint : PMF (Fin c.card × (Fin n → Y)) :=
  (c.codeChannel W).joint c.messageDist

/-- The joint law of message and output block, evaluated. -/
theorem msgOutJoint_apply (m : Fin c.card) (y : Fin n → Y) :
    (c.msgOutJoint W) (m, y)
      = (c.card : ℝ≥0∞)⁻¹ * (W.power n).transition (c.encode m) y := by
  have := c.nonempty_fin
  simp [BlockCode.msgOutJoint, BlockCode.messageDist, FiniteDMC.uniformPMF_apply]

/-- The joint law of the transmitted input block and the received block, the message being
uniform. -/
noncomputable def inOutJoint : PMF ((Fin n → X) × (Fin n → Y)) :=
  (W.power n).joint (c.messageDist.map c.encode)

end BlockCode

end FiniteDMC
