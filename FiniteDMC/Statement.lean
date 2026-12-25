/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan, Ashot N. Harutyunyan
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The definitions the coding theorem is stated in

Shannon entropy and mutual information (by inclusion-exclusion) of a distribution on a finite
type, a finite discrete memoryless channel with its `n`-fold memoryless extension, the joint
input-output law and the capacity `sup_p I(p ; W)`, and fixed-length block codes with their rate
and average error probability. `Challenge.lean` repeats this file verbatim.
-/

@[expose] public section

namespace FiniteDMC

open Finset
open scoped ENNReal

section Entropy

variable {α β Z : Type*}

/-- The masses of a `PMF` on a finite type sum to `1`. -/
theorem sum_coe_eq_one [Fintype α] (p : PMF α) : ∑ a, p a = 1 := by
  rw [← p.tsum_coe, tsum_fintype]

/-- The Shannon entropy `H(p) = -∑ a, p a * log₂ (p a)` of a distribution on a finite type,
measured in bits. -/
noncomputable def entropy [Fintype α] (p : PMF α) : ℝ :=
  -∑ a : α, (p a).toReal * Real.logb 2 (p a).toReal

/-- The mutual information `I(A ; B) = H(A) + H(B) - H(A, B)` of a joint distribution `μ` on
`α × β`, measured in bits. -/
noncomputable def mutualInfo [Fintype α] [Fintype β] (μ : PMF (α × β)) : ℝ :=
  entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ

end Entropy

section Channel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A discrete memoryless channel with finite input alphabet `X` and finite output alphabet `Y`:
a stochastic matrix, presented as a map from inputs to output distributions. -/
structure DMC (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- `transition x` is the output distribution given input `x`. -/
  transition : X → PMF Y

/-- The transition probabilities of the `n`-fold memoryless extension of `W` sum to `1`.

This is the normalisation obligation for `DMC.power`; it is `Fintype.prod_sum` together with the
fact that each row of `W` sums to `1`. -/
theorem power_sum_eq_one (W : DMC X Y) (n : ℕ) (x : Fin n → X) :
    ∑ y : Fin n → Y, ∏ i, W.transition (x i) (y i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ sum_coe_eq_one (W.transition (x i))

/-- The `n`-fold memoryless extension `Wⁿ` of a DMC `W`: a DMC from length-`n` input blocks to
length-`n` output blocks whose transition law is the product of the per-symbol transition laws.

Memorylessness is built into the definition rather than being an extra hypothesis. -/
noncomputable def DMC.power (W : DMC X Y) (n : ℕ) : DMC (Fin n → X) (Fin n → Y) where
  transition x := PMF.ofFintype (fun y ↦ ∏ i, W.transition (x i) (y i)) (power_sum_eq_one W n x)

/-- The joint input-output mass function is normalised. -/
theorem joint_sum_eq_one (W : DMC X Y) (p : PMF X) :
    ∑ z : X × Y, p z.1 * W.transition z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ x, ∑ y, p x * W.transition x y = ∑ x, p x * ∑ y, W.transition x y :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x, p x := Finset.sum_congr rfl fun x _ ↦ by rw [sum_coe_eq_one, mul_one]
    _ = 1 := sum_coe_eq_one p

/-- The joint input-output distribution on `X × Y` obtained by feeding the input law `p` into the
channel `W`.

Presented as an explicit mass function `p x * W (y ∣ x)` rather than as `p.bind`, so that
`DMC.joint_apply` holds by `rfl`; this matches `DMC.power` and keeps the entropy computations
below purely calculational. -/
noncomputable def DMC.joint (W : DMC X Y) (p : PMF X) : PMF (X × Y) :=
  PMF.ofFintype (fun z ↦ p z.1 * W.transition z.1 z.2) (joint_sum_eq_one W p)

/-- The mutual information `I(p ; W)` between the input and the output of `W` when the input is
distributed according to `p`, in bits. -/
noncomputable def DMC.mutualInfo (W : DMC X Y) (p : PMF X) : ℝ :=
  FiniteDMC.mutualInfo (W.joint p)

/-- The capacity `C = sup_p I(p ; W)` of a finite DMC, in bits per channel use.

Stated as a supremum: attainment is a separate theorem, not a prerequisite. -/
noncomputable def DMC.capacity (W : DMC X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ W.mutualInfo p)

end Channel

section Code

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

/-- A fixed-length block code of length `n` for alphabets `X` and `Y`: `card` messages, a
deterministic encoder into length-`n` input blocks, and a deterministic decoder from length-`n`
output blocks. -/
structure BlockCode (X Y : Type*) [Fintype X] [Fintype Y] (n : ℕ) where
  /-- The number of messages. -/
  card : ℕ
  /-- There is at least one message, so that the uniform message law exists. -/
  card_pos : 0 < card
  /-- The encoder. -/
  encode : Fin card → Fin n → X
  /-- The decoder. -/
  decode : (Fin n → Y) → Fin card

namespace BlockCode

variable (c : BlockCode X Y n) (W : DMC X Y)

/-- The rate `log₂ c.card / n` of a block code, in bits per channel use. -/
noncomputable def rate : ℝ := Real.logb 2 c.card / n

/-- The probability that the decoder does not return `m` when `m` was sent. -/
noncomputable def condError (m : Fin c.card) : ℝ :=
  ∑ y : Fin n → Y, if c.decode y = m then 0 else ((W.power n).transition (c.encode m) y).toReal

/-- The average error probability of a block code, the message being uniform. -/
noncomputable def avgError : ℝ :=
  (c.card : ℝ)⁻¹ * ∑ m : Fin c.card, c.condError W m

end BlockCode

end Code

end FiniteDMC
