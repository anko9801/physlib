/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Young's convolution inequality for `L¹ ⋆ L¹` and `L¹ ⋆ L²`

The convolution of an integrable function with an integrable or square-integrable function
is controlled by the product of the norms, on any translation-invariant measure.

## i. Overview

All statements are about extended nonnegative functions `a b : G → ℝ≥0∞` and the convolution
integral `∫⁻ y, a y * b (x - y)`, so no integrability side conditions are needed. The
`L¹ ⋆ L¹` bound is an equality by Tonelli's theorem and translation invariance. The `L¹ ⋆ L²`
bound applies the Cauchy–Schwarz inequality `(∫ a b)² ≤ (∫ a)(∫ a b²)` at each point before
integrating.

## ii. Key results

- `ENNReal.lintegral_convolution_eq` : `∫∫ a(y) b(x - y) = (∫ a)(∫ b)`.
- `ENNReal.sq_lintegral_mul_le` : the weighted Cauchy–Schwarz inequality.
- `ENNReal.lintegral_sq_convolution_le` : `∫ (a ⋆ b)² ≤ (∫ a)² ∫ b²`.

## iii. Table of contents

- A. The `L¹ ⋆ L¹` identity
- B. The `L¹ ⋆ L²` inequality

## iv. References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorem 4.2.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ENNReal

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G] [MeasurableSub₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-! ## A. The `L¹ ⋆ L¹` identity -/

omit [MeasurableAdd G] [SFinite μ] [μ.IsAddRightInvariant] in
lemma measurable_convolution_integrand {a b : G → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun z : G × G => a z.2 * b (z.1 - z.2)) :=
  (ha.comp measurable_snd).mul (hb.comp measurable_sub)

/-- Tonelli's theorem for the convolution integral. -/
lemma lintegral_convolution_eq {a b : G → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ x, ∫⁻ y, a y * b (x - y) ∂μ ∂μ = (∫⁻ y, a y ∂μ) * ∫⁻ x, b x ∂μ := by
  rw [lintegral_lintegral_swap (measurable_convolution_integrand ha hb).aemeasurable,
    ← lintegral_mul_const _ ha]
  refine lintegral_congr fun y => ?_
  rw [lintegral_const_mul (a y)
      (show Measurable fun x => b (x - y) from hb.comp (measurable_id.sub_const y)),
    lintegral_sub_right_eq_self (fun x => b x) y]

/-! ## B. The `L¹ ⋆ L²` inequality -/

private lemma rpow_half_mul_self (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

private lemma sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [sq, rpow_half_mul_self]

/-- The Cauchy–Schwarz inequality with weight `a`: `(∫ a c)² ≤ (∫ a)(∫ a c²)`. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {a c : α → ℝ≥0∞}
    (ha : AEMeasurable a ν) (hc : AEMeasurable c ν) :
    (∫⁻ y, a y * c y ∂ν) ^ 2 ≤ (∫⁻ y, a y ∂ν) * ∫⁻ y, a y * c y ^ 2 ∂ν := by
  have hf : AEMeasurable (fun y => a y ^ (1 / 2 : ℝ)) ν := ha.pow_const _
  have hg : AEMeasurable (fun y => a y ^ (1 / 2 : ℝ) * c y) ν := hf.mul hc
  have h := lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  have hfg : ∀ y, ((fun y => a y ^ (1 / 2 : ℝ)) * fun y => a y ^ (1 / 2 : ℝ) * c y) y =
      a y * c y := fun y => by
    simp only [Pi.mul_apply, ← mul_assoc, rpow_half_mul_self]
  have hf2 : ∀ y, (a y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a y := fun y => by
    rw [rpow_two, sq_rpow_half]
  have hg2 : ∀ y, (a y ^ (1 / 2 : ℝ) * c y) ^ (2 : ℝ) = a y * c y ^ 2 := fun y => by
    rw [rpow_two, mul_pow, sq_rpow_half]
  simp only [hfg, hf2, hg2] at h
  calc (∫⁻ y, a y * c y ∂ν) ^ 2
      ≤ ((∫⁻ y, a y ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, a y * c y ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half]

/-- **Young's inequality** `‖a ⋆ b‖₂ ≤ ‖a‖₁ ‖b‖₂`, squared. -/
lemma lintegral_sq_convolution_le {a b : G → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ 2 ∂μ ≤
      (∫⁻ y, a y ∂μ) ^ 2 * ∫⁻ x, b x ^ 2 ∂μ := by
  calc ∫⁻ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, (∫⁻ y, a y ∂μ) * ∫⁻ y, a y * b (x - y) ^ 2 ∂μ ∂μ :=
        lintegral_mono fun x => sq_lintegral_mul_le ha.aemeasurable
          (hb.comp (measurable_const.sub measurable_id)).aemeasurable
    _ = (∫⁻ y, a y ∂μ) * ∫⁻ x, ∫⁻ y, a y * b (x - y) ^ 2 ∂μ ∂μ := by
        refine lintegral_const_mul _ ?_
        exact (measurable_convolution_integrand ha (hb.pow_const 2)).lintegral_prod_right'
    _ = _ := by
        rw [lintegral_convolution_eq ha (hb.pow_const 2), sq, mul_assoc]

end ENNReal
