/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan, Ashot N. Harutyunyan
-/
module

public import FiniteDMC.EntropyBounds

/-!
# Finite discrete memoryless channels and their capacity

A finite discrete memoryless channel (DMC) with finite input alphabet `X` and finite output
alphabet `Y` is a stochastic matrix, i.e. a map `X → PMF Y`.

## Main definitions

* `FiniteDMC.DMC X Y` : a finite DMC.
* `FiniteDMC.DMC.power W n` : the `n`-fold memoryless extension `Wⁿ`, a DMC from `Fin n → X` to
  `Fin n → Y`.  Memorylessness is *manifest*: the transition law is literally the product
  `∏ i, W (y i ∣ x i)`, not a property proved after the fact.
* `FiniteDMC.DMC.joint W p` : the joint input-output law on `X × Y` induced by an input law `p`.
* `FiniteDMC.DMC.mutualInfo W p` : `I(p ; W)`, the mutual information across `W` at input law `p`.
* `FiniteDMC.DMC.capacity W` : `C = sup_p I(p ; W)`, in bits per channel use.

## Main statements

* `FiniteDMC.DMC.entropy_joint` : the chain rule `H(X, Y) = H(X) + ∑ₓ p x · H(W(· ∣ x))`.
* `FiniteDMC.DMC.mutualInfo_eq` : the normal form `I(p ; W) = H(Y) - ∑ₓ p x · H(W(· ∣ x))`, which
  is what makes the capacity bound and the data-processing step routine.
* `FiniteDMC.bddAbove_range_mutualInfo` : capacity is a supremum of a bounded set, so it is not
  the junk value `0`.
* `FiniteDMC.entropy_power_transition` : `H(Wⁿ(· ∣ x)) = ∑ᵢ H(W(· ∣ xᵢ))` — where memorylessness
  is cashed in.
* `FiniteDMC.power_bind_map_proj` : the `i`-th output coordinate depends on the input only through
  the `i`-th input coordinate.

## Implementation notes

* **Blocks are `Fin n → X`, not `Vector X n`.**  `Fin n → X` is automatically a `Fintype`, the
  product `∏ i, W (y i ∣ x i)` is a plain `Finset.prod`, and `Mathlib`'s `List.Vector` API is
  explicitly documented as incomplete.  See `GOAL.md` (decision D-3).
* **Capacity is a supremum, not a maximum.**  `sSup` over the range of `p ↦ I(p ; W)`.  That the
  supremum is attained is a separate later theorem requiring compactness of the simplex and
  continuity of `mutualInfo`; it is deliberately *not* a prerequisite for stating capacity.
  See `GOAL.md` (decision D-7).
-/

@[expose] public section

namespace FiniteDMC

open Finset
open scoped ENNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]

@[simp]
theorem DMC.power_transition_apply (W : DMC X Y) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (W.power n).transition x y = ∏ i, W.transition (x i) (y i) := rfl

@[simp]
theorem DMC.joint_apply (W : DMC X Y) (p : PMF X) (x : X) (y : Y) :
    W.joint p (x, y) = p x * W.transition x y := rfl

/-- The input marginal of the joint law is the input law. -/
@[simp]
theorem DMC.joint_map_fst (W : DMC X Y) (p : PMF X) :
    (W.joint p).map Prod.fst = p := by
  classical
  ext x
  rw [map_apply_fintype, Fintype.sum_prod_type]
  simp only [DMC.joint, PMF.ofFintype_apply]
  rw [Finset.sum_eq_single x]
  · simp [← Finset.mul_sum, sum_coe_eq_one]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The output marginal of the joint law is the input law pushed through the channel. -/
@[simp]
theorem DMC.joint_map_snd (W : DMC X Y) (p : PMF X) :
    (W.joint p).map Prod.snd = p.bind W.transition := by
  classical
  ext y
  rw [map_apply_fintype, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [DMC.joint, PMF.ofFintype_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The entropy of the joint law splits as input entropy plus average conditional entropy:
`H(X, Y) = H(X) + ∑ₓ p x · H(W(· ∣ x))`.

This is the chain rule for a channel joint, and it is the workhorse for everything below. -/
theorem DMC.entropy_joint (W : DMC X Y) (p : PMF X) :
    entropy (W.joint p) = entropy p + ∑ x, (p x).toReal * entropy (W.transition x) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a * b) * Real.logb 2 (a * b) = (a * b) * Real.logb 2 a + (a * b) * Real.logb 2 b := by
    intro a b ha hb
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h]; simp
    rcases eq_or_lt_of_le hb with h' | h'
    · rw [← h']; simp
    · rw [Real.logb, Real.logb, Real.logb, Real.log_mul (ne_of_gt h) (ne_of_gt h')]
      ring
  have expand : ∀ x : X, ∑ y : Y, ((p x).toReal * (W.transition x y).toReal) *
        Real.logb 2 ((p x).toReal * (W.transition x y).toReal)
      = (p x).toReal * Real.logb 2 (p x).toReal - (p x).toReal * entropy (W.transition x) := by
    intro x
    have hsum : ∑ y : Y, (W.transition x y).toReal = 1 := sum_toReal_eq_one _
    have hent : ∑ y : Y, (W.transition x y).toReal * Real.logb 2 (W.transition x y).toReal
        = -entropy (W.transition x) := by
      rw [entropy, neg_neg]
    calc ∑ y : Y, ((p x).toReal * (W.transition x y).toReal) *
            Real.logb 2 ((p x).toReal * (W.transition x y).toReal)
        = ∑ y : Y, ((p x).toReal * Real.logb 2 (p x).toReal * (W.transition x y).toReal
            + (p x).toReal * ((W.transition x y).toReal
                * Real.logb 2 (W.transition x y).toReal)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [key _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
          ring
      _ = (p x).toReal * Real.logb 2 (p x).toReal * (∑ y : Y, (W.transition x y).toReal)
            + (p x).toReal * (∑ y : Y, (W.transition x y).toReal
                * Real.logb 2 (W.transition x y).toReal) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (p x).toReal * Real.logb 2 (p x).toReal
            - (p x).toReal * entropy (W.transition x) := by
          rw [hsum, hent]; ring
  rw [entropy, Fintype.sum_prod_type]
  simp only [DMC.joint_apply, ENNReal.toReal_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ expand x, Finset.sum_sub_distrib, entropy]
  ring

/-- Mutual information across a channel in terms of output entropy minus average conditional
entropy: `I(p ; W) = H(Y) - ∑ₓ p x · H(W(· ∣ x))`. -/
theorem DMC.mutualInfo_eq (W : DMC X Y) (p : PMF X) :
    W.mutualInfo p
      = entropy (p.bind W.transition) - ∑ x, (p x).toReal * entropy (W.transition x) := by
  rw [DMC.mutualInfo, FiniteDMC.mutualInfo, W.joint_map_fst p, W.joint_map_snd p,
    W.entropy_joint p]
  ring

/-- The set of achievable mutual informations of a finite DMC is bounded above.

Needed for `sSup` to mean what it should: without it `DMC.capacity` would be the junk value `0`.
Mathematically `I(p ; W) ≤ log₂ (Fintype.card X)`, but any bound will do. -/
theorem bddAbove_range_mutualInfo (W : DMC X Y) :
    BddAbove (Set.range fun p : PMF X ↦ W.mutualInfo p) := by
  classical
  refine ⟨Real.logb 2 (Fintype.card Y), ?_⟩
  rintro _ ⟨p, rfl⟩
  have : Nonempty Y := nonempty_of_pmf (p.bind W.transition)
  change W.mutualInfo p ≤ _
  rw [W.mutualInfo_eq p]
  have h1 : entropy (p.bind W.transition) ≤ Real.logb 2 (Fintype.card Y) :=
    entropy_le_logb_card _
  have h2 : 0 ≤ ∑ x, (p x).toReal * entropy (W.transition x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)
  linarith

/-- Every achievable mutual information is at most the capacity. -/
theorem DMC.mutualInfo_le_capacity (W : DMC X Y) (p : PMF X) : W.mutualInfo p ≤ W.capacity :=
  le_csSup (bddAbove_range_mutualInfo W) ⟨p, rfl⟩

/-- **Entropy of a product distribution is the sum of the factors' entropies.**  Applied to
`W.power n`, this is exactly where memorylessness is cashed in. -/
theorem entropy_power_transition (W : DMC X Y) (n : ℕ) (x : Fin n → X) :
    entropy ((W.power n).transition x) = ∑ i, entropy (W.transition (x i)) := by
  classical
  have ht : ∀ j : Fin n, ∑ a, (W.transition (x j) a).toReal = 1 := fun j ↦ sum_toReal_eq_one _
  have hpt : ∀ y : Fin n → Y,
      (∏ i, (W.transition (x i) (y i)).toReal) *
          Real.logb 2 (∏ i, (W.transition (x i) (y i)).toReal)
      = ∑ i, (∏ j, (W.transition (x j) (y j)).toReal) *
          Real.logb 2 ((W.transition (x i) (y i)).toReal) := by
    intro y
    rcases eq_or_lt_of_le (Finset.prod_nonneg
        (fun i _ ↦ (ENNReal.toReal_nonneg : (0:ℝ) ≤ (W.transition (x i) (y i)).toReal))) with h | h
    · rw [← h]; simp
    · rw [logb_prod_of_pos _ _ (pos_of_prod_pos _ _ (fun i _ ↦ ENNReal.toReal_nonneg) h),
        Finset.mul_sum]
  rw [entropy]
  simp only [DMC.power_transition_apply, ENNReal.toReal_prod]
  rw [Finset.sum_congr rfl fun y _ ↦ hpt y, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ ↦
    sum_prod_mul (fun j a ↦ (W.transition (x j) a).toReal) ht i
      (fun a ↦ Real.logb 2 (W.transition (x i) a).toReal)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- The `i`-th output coordinate of a memoryless block channel depends on the input only through
the `i`-th input coordinate. -/
theorem power_bind_map_proj (W : DMC X Y) (n : ℕ) (q : PMF (Fin n → X)) (i : Fin n) :
    (q.bind (W.power n).transition).map (fun y ↦ y i)
      = (q.map (fun x ↦ x i)).bind W.transition := by
  classical
  have hmarg : ∀ (x : Fin n → X) (a : Y),
      ∑ y : Fin n → Y, (if a = y i then ∏ j, W.transition (x j) (y j) else 0)
        = W.transition (x i) a := by
    intro x a
    have h := sum_prod_mul (fun j (b : Y) ↦ W.transition (x j) b)
      (fun j ↦ sum_coe_eq_one _) i (fun b ↦ if a = b then (1 : ℝ≥0∞) else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    simp
  ext a
  rw [map_apply_fintype, PMF.bind_apply, tsum_fintype]
  have hL : ∑ y : Fin n → Y, (if a = y i then (q.bind (W.power n).transition) y else 0)
      = ∑ x : Fin n → X, q x * W.transition (x i) a := by
    have hstep : ∀ y : Fin n → Y, (if a = y i then (q.bind (W.power n).transition) y else 0)
        = ∑ x : Fin n → X, (if a = y i then q x * ∏ j, W.transition (x j) (y j) else 0) := by
      intro y
      rw [PMF.bind_apply, tsum_fintype]
      split
      · simp only [DMC.power_transition_apply]
      · simp
    rw [Finset.sum_congr rfl fun y _ ↦ hstep y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hmarg x a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split <;> simp
  have hR : ∑ b : X, (q.map fun x ↦ x i) b * W.transition b a
      = ∑ x : Fin n → X, q x * W.transition (x i) a := by
    calc ∑ b : X, (q.map fun x ↦ x i) b * W.transition b a
        = ∑ b : X, ∑ x : Fin n → X, (if b = x i then q x else 0) * W.transition b a := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_apply_fintype, Finset.sum_mul]
      _ = ∑ x : Fin n → X, ∑ b : X, (if b = x i then q x else 0) * W.transition b a :=
          Finset.sum_comm
      _ = ∑ x : Fin n → X, q x * W.transition (x i) a := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single (x i)]
          · simp
          · intro b _ hb; simp [hb]
          · simp
  rw [hL, hR]

end FiniteDMC
