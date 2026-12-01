/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Concentration under rank-one deformations

## i. Overview

The maps `x ↦ x + n • (l x • v)` select the direction of `v` off the zero set of `l`.
For symbols invariant under nonzero real rescaling, both signs select the same value.

## ii. Key results

- `MeasureTheory.tendsto_integral_rankOne_mul` computes the limit against any integrable weight.

## iii. Table of contents

- A. Weighted concentration

## iv. References

None.
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped Topology

/-! ## A. Weighted concentration -/

/-- A bounded degree-zero symbol continuous off the origin concentrates at the direction
of a rank-one deformation. The measure can be arbitrary if the zero set of the coefficient
is null, and the integrable weight may change sign. -/
lemma tendsto_integral_rankOne_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {μ : Measure V}
    {m l : V → ℝ} {v : V} {w : V → ℝ} {C : ℝ} (hv : v ≠ 0) (hm : Measurable m)
    (hbound : ∀ x, |m x| ≤ C) (hcont : ∀ x ≠ 0, ContinuousAt m x)
    (hscale : ∀ (a : ℝ), a ≠ 0 → ∀ x, m (a • x) = m x)
    (hl : Measurable l) (hne : ∀ᵐ x ∂μ, l x ≠ 0) (hw : Integrable w μ) :
    Tendsto (fun n : ℕ => ∫ x, m (x + (n : ℝ) • (l x • v)) * w x ∂μ) atTop
      (𝓝 (m v * ∫ x, w x ∂μ)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖w x‖)
  · intro n
    apply AEStronglyMeasurable.mul _ hw.aestronglyMeasurable
    exact (hm.comp (measurable_id.add
      (measurable_const.smul (hl.smul measurable_const)))).aestronglyMeasurable
  · exact hw.norm.const_mul C
  · intro n
    exact .of_forall fun x => by rw [norm_mul]; gcongr; exact hbound _
  · filter_upwards [hne] with x hx
    apply Filter.Tendsto.mul_const
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht := (hi.smul_const x).add_const (l x • v)
    simp only [zero_smul, zero_add] at ht
    have hm' := (hcont _ (smul_ne_zero hx hv)).tendsto.comp ht
    rw [hscale _ hx] at hm'
    apply hm'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simpa [Function.comp_apply, smul_add, smul_smul, hn'] using
      hscale (n : ℝ)⁻¹ (inv_ne_zero hn') (x + (n : ℝ) • (l x • v))

end MeasureTheory
