/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan, Ashot N. Harutyunyan
-/
module

public import FiniteDMC.Entropy
public import Mathlib.Probability.Distributions.Uniform

/-!
# Basic bounds on Shannon entropy

The first layer of actual entropy theory, as opposed to the definitions in `FiniteDMC.Entropy`.
Mathlib has none of this for distributions on a `Fintype`, so it is built here.

Everything rests on one analytic fact, `Real.log_le_sub_one_of_pos`; there is no appeal to Jensen's
inequality or to convexity machinery.

## Main statements

* `FiniteDMC.entropy_nonneg` : `0 ≤ H(p)`.
* `FiniteDMC.entropy_le_neg_sum_mul_logb` : Gibbs' inequality against an arbitrary *sub-probability
  weight*, `H(p) ≤ -∑ p log₂ w` whenever `w ≥ 0` and `∑ w ≤ 1`.
* `FiniteDMC.entropy_le_crossEntropy` : the same against a reference `PMF`.
* `FiniteDMC.entropy_le_logb_card` : the maximum-entropy bound `H(p) ≤ log₂ |α|`.
* `FiniteDMC.entropy_le_sum_entropy_proj` : subadditivity across coordinates,
  `H(Y₁ … Yₙ) ≤ ∑ᵢ H(Yᵢ)`.

## Implementation notes

Gibbs' inequality is stated with the absolute-continuity hypothesis `∀ a, w a = 0 → p a = 0`
rather than `∀ a, 0 < w a`, because Fano's inequality builds its reference from an output marginal
that may genuinely vanish somewhere.

It is also stated for a *sub-probability* weight (`∑ w ≤ 1`) rather than a `PMF`.  This is what
lets Fano's inequality avoid a case split on `|M| = 1`: the reference weight used there has total
mass `1` when `|M| ≥ 2` and mass `1/2` when `|M| = 1`, and the inequality is indifferent.
-/

@[expose] public section

namespace FiniteDMC

open Finset

variable {α : Type*}

/-- The real-valued mass of a `PMF` lies in `[0, 1]`. -/
theorem toReal_apply_le_one (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal (p.apply_ne_top a) ENNReal.one_ne_top).2 (p.coe_le_one a)

variable [Fintype α]

/-- Shannon entropy is nonnegative. -/
theorem entropy_nonneg (p : PMF α) : 0 ≤ entropy p := by
  rw [entropy, neg_nonneg]
  refine Finset.sum_nonpos fun a _ ↦ ?_
  have h0 : (0 : ℝ) ≤ (p a).toReal := ENNReal.toReal_nonneg
  have hlog := Real.logb_nonpos one_lt_two h0 (toReal_apply_le_one p a)
  nlinarith

/-- Gibbs' inequality against an arbitrary sub-probability weight. -/
theorem entropy_le_neg_sum_mul_logb (p : PMF α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a ≤ 1) (hac : ∀ a, w a = 0 → p a = 0) :
    entropy p ≤ -∑ a, (p a).toReal * Real.logb 2 (w a) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have key : ∑ a, (p a).toReal * (Real.log (w a) - Real.log (p a).toReal) ≤ 0 := by
    have step : ∀ a ∈ Finset.univ,
        (p a).toReal * (Real.log (w a) - Real.log (p a).toReal) ≤ w a - (p a).toReal := by
      intro a _
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (p a).toReal) with hp | hp
      · rw [← hp]; simpa using hw a
      · have hwpos : 0 < w a := by
          rcases eq_or_lt_of_le (hw a) with h | h
          · exfalso
            have := hac a h.symm
            rw [this] at hp; simp at hp
          · exact h
        have hdiv := Real.log_le_sub_one_of_pos (div_pos hwpos hp)
        rw [Real.log_div (ne_of_gt hwpos) (ne_of_gt hp)] at hdiv
        have hmul := mul_le_mul_of_nonneg_left hdiv hp.le
        have heq : (p a).toReal * (w a / (p a).toReal - 1) = w a - (p a).toReal := by field_simp
        linarith
    calc ∑ a, (p a).toReal * (Real.log (w a) - Real.log (p a).toReal)
        ≤ ∑ a, (w a - (p a).toReal) := Finset.sum_le_sum step
      _ = (∑ a, w a) - 1 := by rw [Finset.sum_sub_distrib, sum_toReal_eq_one]
      _ ≤ 0 := by linarith
  rw [entropy, neg_le_neg_iff, ← sub_nonpos, ← Finset.sum_sub_distrib]
  have hrw : ∀ a : α, (p a).toReal * Real.logb 2 (w a) - (p a).toReal * Real.logb 2 (p a).toReal
      = (p a).toReal * (Real.log (w a) - Real.log (p a).toReal) / Real.log 2 := by
    intro a; simp only [Real.logb]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ hrw a, ← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg key hlog2.le

/-- **Gibbs' inequality**: the entropy of `p` is at most its cross-entropy against any reference
law `q` that does not vanish where `p` does not. -/
theorem entropy_le_crossEntropy (p q : PMF α) (h : ∀ a, q a = 0 → p a = 0) :
    entropy p ≤ -∑ a, (p a).toReal * Real.logb 2 (q a).toReal :=
  entropy_le_neg_sum_mul_logb p (fun a ↦ (q a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (le_of_eq (sum_toReal_eq_one q))
    (fun a ha ↦ h a ((ENNReal.toReal_eq_zero_iff _).1 ha |>.resolve_right (q.apply_ne_top a)))

/-- **Maximum entropy**: a distribution on a finite type has entropy at most `log₂` of the
cardinality, attained by the uniform law. -/
theorem entropy_le_logb_card [Nonempty α] (p : PMF α) :
    entropy p ≤ Real.logb 2 (Fintype.card α) := by
  have hcard : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hne : ∀ a : α, (FiniteDMC.uniformPMF α) a = 0 → p a = 0 := by
    intro a ha
    rw [FiniteDMC.uniformPMF_apply] at ha
    rw [ENNReal.inv_eq_zero] at ha
    exact absurd ha (by simp)
  refine (entropy_le_crossEntropy p (FiniteDMC.uniformPMF α) hne).trans_eq ?_
  simp only [FiniteDMC.uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.logb_inv, mul_neg, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul,
    sum_toReal_eq_one, one_mul]

/-- If a product of nonnegative reals is positive then every factor is. -/
theorem pos_of_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : 0 < ∏ i ∈ s, f i) : ∀ i ∈ s, 0 < f i := by
  intro i hi
  rcases eq_or_lt_of_le (hf i hi) with he | hlt
  · exfalso
    rw [Finset.prod_eq_zero hi he.symm] at h
    exact lt_irrefl 0 h
  · exact hlt

/-- Base-2 logarithm of a product of positive factors. -/
theorem logb_prod_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  simp only [Real.logb, ← Finset.sum_div]
  congr 1
  exact Real.log_prod fun i hi ↦ ne_of_gt (hf i hi)

/-- **Subadditivity of entropy** across coordinates: a joint law on `Fin n → α` has entropy at
most the sum of its coordinate marginals' entropies. -/
theorem entropy_le_sum_entropy_proj {n : ℕ} (p : PMF (Fin n → α)) :
    entropy p ≤ ∑ i, entropy (p.map fun y ↦ y i) := by
  classical
  set m : Fin n → PMF α := fun i ↦ p.map (fun y ↦ y i) with hm
  have hdom : ∀ (y : Fin n → α) (i : Fin n), p y ≤ m i (y i) := fun y i ↦ le_map_apply p _ y
  have hwnonneg : ∀ y : Fin n → α, 0 ≤ ∏ i, (m i (y i)).toReal :=
    fun y ↦ Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  have hw1 : ∑ y : Fin n → α, ∏ i, (m i (y i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (a : α) ↦ (m i a).toReal)]
    exact Finset.prod_eq_one fun i _ ↦ sum_toReal_eq_one _
  have hac : ∀ y : Fin n → α, (∏ i, (m i (y i)).toReal) = 0 → p y = 0 := by
    intro y hy
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 hy
    have hz : m i (y i) = 0 := by
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left ((m i).apply_ne_top _)] at hi
    exact le_antisymm (hz ▸ hdom y i) _root_.zero_le
  have hgibbs := entropy_le_neg_sum_mul_logb p (fun y ↦ ∏ i, (m i (y i)).toReal)
    hwnonneg (le_of_eq hw1) hac
  have hsplit : ∀ y : Fin n → α, (p y).toReal * Real.logb 2 (∏ i, (m i (y i)).toReal)
      = ∑ i, (p y).toReal * Real.logb 2 (m i (y i)).toReal := by
    intro y
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (p y).toReal) with h | h
    · rw [← h]; simp
    · have hpos : ∀ i ∈ Finset.univ, 0 < (m i (y i)).toReal := fun i _ ↦
        lt_of_lt_of_le h (ENNReal.toReal_mono ((m i).apply_ne_top _) (hdom y i))
      rw [logb_prod_of_pos _ _ hpos, Finset.mul_sum]
  have hinner : ∀ i : Fin n, ∑ y : Fin n → α, (p y).toReal * Real.logb 2 (m i (y i)).toReal
      = -entropy (m i) := by
    intro i
    rw [entropy, neg_neg]
    exact (sum_map_toReal_mul p (fun y ↦ y i) (fun a ↦ Real.logb 2 (m i a).toReal)).symm
  rw [Finset.sum_congr rfl fun y _ ↦ hsplit y, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ ↦ hinner i] at hgibbs
  simpa using hgibbs

end FiniteDMC
