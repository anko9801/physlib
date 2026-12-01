/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Probability averages of multipliers on L²

A probability average of bounded multiplication operators acts by the averaged coefficient.

## i. Overview

Testing against arbitrary L² functions permits the exchange of integrals without using point
evaluation as a functional on L².

## ii. Key results

- `MeasureTheory.L2.integral_multiplier_ae` identifies the averaged L² function almost everywhere.

## iii. Table of contents

- A. Averaging bounded coefficients

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open Filter Function
open scoped InnerProductSpace

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z}
  [SFinite μ] [IsProbabilityMeasure ν]

/-! ## A. Averaging bounded coefficients -/

/-- The Bochner average of a family of uniformly bounded multipliers on one L² input is
multiplication by the pointwise average, up to an almost-everywhere equality. -/
lemma integral_multiplier_ae (m : Z → X → ℂ) (hm : Measurable (uncurry m)) {C : ℝ}
    (hb : ∀ z x, ‖m z x‖ ≤ C) (v : Lp ℂ 2 μ) (U : Z → Lp ℂ 2 μ) (hi : Integrable U ν)
    (hu : ∀ z, ⇑(U z) =ᵐ[μ] fun x => m z x * v x) :
    ⇑(∫ z, U z ∂ν) =ᵐ[μ] fun x => (∫ z, m z x ∂ν) * v x := by
  let avg := fun x => ∫ z, m z x ∂ν
  have hm' : AEStronglyMeasurable avg μ :=
    hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hb' (x : X) : ‖avg x‖ ≤ C := by
    simpa [avg] using norm_integral_le_of_norm_le (μ := ν) (integrable_const C)
      (ae_of_all _ fun z => hb z x)
  have hv : MemLp (fun x => avg x * v x) 2 μ := (Lp.memLp v).of_le_mul
    (c := C) (hm'.mul (Lp.aestronglyMeasurable v)) (ae_of_all _ fun x => by
      rw [norm_mul]; gcongr; exact hb' x)
  have he : (∫ z, U z ∂ν) = hv.toLp _ := by
    apply ext_inner_left ℂ
    intro w
    have hbase : Integrable (fun p : Z × X => inner ℂ (w p.2) (v p.2)) (ν.prod μ) := by
      simpa only [one_mul] using (integrable_const (μ := ν) (1 : ℂ)).mul_prod
        (integrable_inner (𝕜 := ℂ) w v)
    let F := fun z x => m z x * inner ℂ (w x) (v x)
    have hF : Integrable (uncurry F) (ν.prod μ) := by
      apply (hbase.norm.const_mul C).mono'
        (hm.aestronglyMeasurable.mul hbase.aestronglyMeasurable)
      exact ae_of_all _ fun p => (norm_mul ..).le.trans
        (mul_le_mul_of_nonneg_right (hb p.1 p.2) (norm_nonneg _))
    change innerSL ℂ w (∫ z, U z ∂ν) = _
    rw [← (innerSL ℂ w).integral_comp_comm hi]
    calc
      _ = ∫ z, ∫ x, F z x ∂μ ∂ν := by
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [innerSL_apply_apply, inner_def]
        apply integral_congr_ae
        filter_upwards [hu z] with x hx
        simp only [F, hx, RCLike.inner_apply, mul_assoc]
      _ = ∫ x, ∫ z, F z x ∂ν ∂μ := integral_integral_swap hF
      _ = _ := by
        rw [inner_def]
        apply integral_congr_ae
        filter_upwards [hv.coeFn_toLp] with x hx
        simp only [F, integral_mul_const, avg, hx, RCLike.inner_apply, mul_assoc]
  rw [he]
  exact hv.coeFn_toLp

end MeasureTheory.L2
