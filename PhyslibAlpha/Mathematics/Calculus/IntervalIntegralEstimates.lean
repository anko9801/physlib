/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integral bounds for paths with a shared linear response

## i. Overview

If a path derivative factors through a bounded linear map, the operator norm controls
its increments. Subtracting two such paths before estimating preserves cancellation.

## ii. Key results

- `intervalIntegral.norm_sub_le_of_hasDerivWithinAt_clm` controls increments on closed intervals.
- `Function.Periodic.tendsto_intervalIntegral_div` computes a continuous-time Cesàro mean.

## iii. Table of contents

- A. Bounds for increments
- B. Periodic means

## iv. References

- Mathlib's fundamental theorem of calculus for one-sided derivatives.
-/

public section

open MeasureTheory Filter
open scoped Topology

/-! ## A. Bounds for increments -/

namespace intervalIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A derivative of the form `L t (v t)` gives an arc-length estimate. The map may depend on
time and only the two integrands need be interval integrable. -/
lemma norm_sub_le_of_hasDerivWithinAt_clm {a b N : ℝ} (hab : a ≤ b)
    {f : ℝ → F} {v : ℝ → E} {L : ℝ → E →L[ℝ] F}
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (L t (v t)) (Set.Ioi t) t)
    (hi : IntervalIntegrable (fun t => L t (v t)) volume a b)
    (hv : IntervalIntegrable (fun t => ‖v t‖) volume a b)
    (hL : ∀ t ∈ Set.Icc a b, ‖L t‖ ≤ N) :
    ‖f b - f a‖ ≤ N * ∫ t in a..b, ‖v t‖ := by
  rw [← integral_eq_sub_of_hasDeriv_right_of_le hab hf hd hi, ← integral_const_mul]
  apply (norm_integral_le_integral_norm hab).trans
  apply integral_mono_on hab hi.norm (hv.const_mul N)
  exact fun t ht => ((L t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg _))

/-- When two paths respond through the same time-dependent operator, only their difference
of input velocities enters the increment of the difference of paths. -/
lemma norm_sub_sub_le_of_hasDerivWithinAt_clm {a b N : ℝ} (hab : a ≤ b)
    {f g : ℝ → F} {v w : ℝ → E} {L : ℝ → E →L[ℝ] F}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hdf : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (L t (v t)) (Set.Ioi t) t)
    (hdg : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt g (L t (w t)) (Set.Ioi t) t)
    (hi : IntervalIntegrable (fun t => L t (v t - w t)) volume a b)
    (hv : IntervalIntegrable (fun t => ‖v t - w t‖) volume a b)
    (hL : ∀ t ∈ Set.Icc a b, ‖L t‖ ≤ N) :
    ‖(f b - g b) - (f a - g a)‖ ≤ N * ∫ t in a..b, ‖v t - w t‖ := by
  apply norm_sub_le_of_hasDerivWithinAt_clm hab (hf.sub hg) (L := L) _ hi hv hL
  intro t ht
  simpa only [map_sub] using (hdf t ht).sub (hdg t ht)

end intervalIntegral

/-! ## B. Periodic means -/

/-- The Bochner mean of a periodic path converges at all real observation times. Integrability
on just one period suffices, and the values may lie in an arbitrary real Banach space. -/
lemma Function.Periodic.tendsto_inv_smul_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {P : ℝ} (hp : Function.Periodic f P)
    (hP : 0 < P) (hf : IntervalIntegrable f volume 0 P) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ s in 0..t, f s) atTop (𝓝 (P⁻¹ • ∫ s in 0..P, f s)) := by
  let a := P⁻¹ • ∫ s in 0..P, f s
  let r t := (∫ s in 0..t, f s) - t • a
  have hi := hp.intervalIntegrable₀ hP.ne' hf
  have hr : Function.Periodic r P := by
    intro t
    simp only [r, hp.intervalIntegral_add_eq_add 0 t hi, zero_add, add_smul]
    have hPa : P • a = ∫ s in 0..P, f s := by simp [a, smul_smul, hP.ne']
    rw [hPa]
    abel
  have hc : Continuous r := (intervalIntegral.continuous_primitive hi 0).sub
    (continuous_id.smul continuous_const)
  have hp' : Function.Periodic (fun t => ‖r t‖) P := fun t => congrArg norm (hr t)
  obtain ⟨B, hB⟩ := (hp'.isBounded_of_continuous hP.ne' hc.norm).bddAbove
  have h : Tendsto (fun t : ℝ => t⁻¹ • r t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (tendsto_bdd_div_atTop_nhds_zero (b := 0)
      (.of_forall fun t => norm_nonneg (r t))
      (.of_forall fun t => hB (Set.mem_range_self t)) tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [norm_smul, abs_of_pos ht, div_eq_inv_mul]
  have hh := h.add_const a
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [r, smul_sub, smul_smul, ht.ne']

/-- Real-valued version of the periodic Bochner mean in division notation. -/
lemma Function.Periodic.tendsto_intervalIntegral_div {f : ℝ → ℝ} {P : ℝ}
    (hp : Function.Periodic f P) (hP : 0 < P) (hf : IntervalIntegrable f volume 0 P) :
    Tendsto (fun t : ℝ => (∫ s in 0..t, f s) / t) atTop (𝓝 ((∫ s in 0..P, f s) / P)) := by
  simpa [smul_eq_mul, div_eq_inv_mul] using hp.tendsto_inv_smul_intervalIntegral hP hf
