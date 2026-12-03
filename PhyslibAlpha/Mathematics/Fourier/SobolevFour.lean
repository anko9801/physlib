/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.L2Convolution
public import PhyslibAlpha.Mathematics.Fourier.SobolevProduct

/-!
# The product of two `H¹` functions in dimension at most three

In dimension `d ≤ 3`, the product of two `H¹(ℝᵈ)` functions is square-integrable, with
`‖u v‖₂ ≤ K^{1/2} ‖u‖_{H¹} ‖v‖_{H¹}` where `K = ∫ (1 + |ξ|)⁻⁴ dξ`. In particular
`‖u‖₄ ≤ K^{1/4} ‖u‖_{H¹}`, the Sobolev embedding `H¹ ⊂ L⁴`.

## i. Overview

An `H¹` function is described by its profile `F = (1 + |ξ|) û ∈ L²`. By the convolution theorem
the Fourier integral of `u v` is `û ⋆ v̂`. By Cauchy–Schwarz,
`|û ⋆ v̂(ξ)|² ≤ (∫ |F(η)|² |G(ξ - η)|² dη) · ∫ (1 + |η|)⁻² (1 + |ξ - η|)⁻² dη`, and a second
Cauchy–Schwarz bounds the last integral by `K`, which is finite when `d < 4`. Integrating in `ξ`
gives `‖û ⋆ v̂‖₂² ≤ K ‖F‖₂² ‖G‖₂²`, and Plancherel's theorem for integrable functions turns this
into the bound on `‖u v‖₂`.

## ii. Key results

- `SobolevFour.l2_weighted_convolution_le` : the weighted Young inequality.
- `SobolevFour.eLpNorm_phys_mul_le` : `‖u v‖₂ ≤ K^{1/2} ‖u‖_{H¹} ‖v‖_{H¹}` for `d ≤ 3`.
- `SobolevFour.eLpNorm_phys_four_le` : `‖u‖₄ ≤ K^{1/4} ‖u‖_{H¹}` for `d ≤ 3`.

## iii. Table of contents

- A. The weighted Young inequality
- B. `H¹` profiles and their physical functions
- C. The product estimate

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), Section 1.4.
-/

@[expose] public noncomputable section

namespace SobolevFour

open MeasureTheory Sobolev FourierTransform
open scoped ENNReal FourierTransform

variable {d : ℕ}

/-! ## A. The weighted Young inequality -/

/-- The constant `K = ∫ (1 + |ξ|)⁻⁴ dξ`. -/
def fourConst (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (weight 1 ξ)⁻¹ ^ 4

lemma fourConst_lt_top (hd : d < 4) : fourConst d < ⊤ := by
  have hi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by simpa [finrank_euclideanSpace_fin] using hd)
  have he : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (weight 1 ξ)⁻¹ ^ 4 = ENNReal.ofReal ((1 + ‖ξ‖) ^ (-(4 : ℝ))) := by
    intro ξ
    rw [← ENNReal.ofReal_pow (by positivity [weight_pos 1 ξ]), weight, Real.rpow_one,
      Real.rpow_neg (by positivity), inv_pow]
    norm_cast
  unfold fourConst
  simp only [he]
  exact Integrable.lintegral_lt_top hi

private lemma measurable_invWeight :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (weight 1 ξ)⁻¹) :=
  ENNReal.measurable_ofReal.comp (measurable_weight 1).inv

private lemma measurable_invWeight_sub (ξ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun η : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (weight 1 (ξ - η))⁻¹) :=
  ENNReal.measurable_ofReal.comp ((measurable_weight 1).comp
    (measurable_const.sub measurable_id)).inv

private lemma sq_rpow_half_mul (x y : ℝ≥0∞) :
    (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) ^ 2 = x * y := by
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- `∫ (1 + |η|)⁻² (1 + |ξ - η|)⁻² dη ≤ K`. -/
lemma lintegral_invWeight_sq_mul_le (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ η, ENNReal.ofReal (weight 1 η)⁻¹ ^ 2 * ENNReal.ofReal (weight 1 (ξ - η))⁻¹ ^ 2 ≤
      fourConst d := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun η => ENNReal.ofReal (weight 1 η)⁻¹ ^ 2)
    (g := fun η => ENNReal.ofReal (weight 1 (ξ - η))⁻¹ ^ 2)
    (measurable_invWeight.pow_const 2).aemeasurable
    ((measurable_invWeight_sub ξ).pow_const 2).aemeasurable
  have h4 : ∀ x : ℝ≥0∞, (x ^ 2) ^ (2 : ℝ) = x ^ 4 := fun x => by
    rw [ENNReal.rpow_two, ← pow_mul]
  have h₂ : ∫⁻ η, (ENNReal.ofReal (weight 1 (ξ - η))⁻¹ ^ 2) ^ (2 : ℝ) = fourConst d := by
    simp_rw [h4]
    exact lintegral_sub_left_eq_self (fun η => ENNReal.ofReal (weight 1 η)⁻¹ ^ 4) ξ
  have h₁ : ∫⁻ η : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (weight 1 η)⁻¹ ^ 2) ^ (2 : ℝ) =
      fourConst d := by
    simp_rw [h4]
    rfl
  simp only [Pi.mul_apply, h₁, h₂] at h
  refine h.trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- **The weighted Young inequality.** For `d < 4`,
`‖(a w⁻¹) ⋆ (b w⁻¹)‖₂ ≤ K^{1/2} ‖a‖₂ ‖b‖₂` with `w = 1 + |ξ|`. -/
lemma l2_weighted_convolution_le {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    l2 (fun ξ => ∫⁻ η, a η * ENNReal.ofReal (weight 1 η)⁻¹ *
      (b (ξ - η) * ENNReal.ofReal (weight 1 (ξ - η))⁻¹)) ≤
      fourConst d ^ (1 / 2 : ℝ) * l2 a * l2 b := by
  have hpt : ∀ ξ, (∫⁻ η, a η * ENNReal.ofReal (weight 1 η)⁻¹ *
      (b (ξ - η) * ENNReal.ofReal (weight 1 (ξ - η))⁻¹)) ^ 2 ≤
      fourConst d * ∫⁻ η, a η ^ 2 * b (ξ - η) ^ 2 := by
    intro ξ
    have hb' : Measurable fun η => b (ξ - η) := hb.comp (measurable_const.sub measurable_id)
    have hw' := measurable_invWeight_sub (d := d) ξ
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun η => a η * b (ξ - η))
      (g := fun η => ENNReal.ofReal (weight 1 η)⁻¹ * ENNReal.ofReal (weight 1 (ξ - η))⁻¹)
      (ha.mul hb').aemeasurable (measurable_invWeight.mul hw').aemeasurable
    have he : ∀ η, (fun η => a η * b (ξ - η)) η *
        (fun η => ENNReal.ofReal (weight 1 η)⁻¹ * ENNReal.ofReal (weight 1 (ξ - η))⁻¹) η =
        a η * ENNReal.ofReal (weight 1 η)⁻¹ *
          (b (ξ - η) * ENNReal.ofReal (weight 1 (ξ - η))⁻¹) := fun η => by ring
    simp only [Pi.mul_apply] at h he
    simp only [he, ENNReal.rpow_two, mul_pow] at h
    calc _ ≤ ((∫⁻ η, a η ^ 2 * b (ξ - η) ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ η, ENNReal.ofReal (weight 1 η)⁻¹ ^ 2 *
            ENNReal.ofReal (weight 1 (ξ - η))⁻¹ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ zero_le h 2
      _ = (∫⁻ η, a η ^ 2 * b (ξ - η) ^ 2) * ∫⁻ η, ENNReal.ofReal (weight 1 η)⁻¹ ^ 2 *
            ENNReal.ofReal (weight 1 (ξ - η))⁻¹ ^ 2 := sq_rpow_half_mul _ _
      _ ≤ (∫⁻ η, a η ^ 2 * b (ξ - η) ^ 2) * fourConst d :=
          mul_le_mul_right (lintegral_invWeight_sq_mul_le ξ) _
      _ = _ := mul_comm _ _
  have hconv := ENNReal.lintegral_convolution_eq (μ := volume) (ha.pow_const 2) (hb.pow_const 2)
  calc l2 _ ≤ (∫⁻ ξ, fourConst d * ∫⁻ η, a η ^ 2 * b (ξ - η) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by norm_num)
    _ = (fourConst d * ((∫⁻ η, a η ^ 2) * ∫⁻ η, b η ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul _
          ((ENNReal.measurable_convolution_integrand (ha.pow_const 2)
            (hb.pow_const 2)).lintegral_prod_right'), hconv]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), l2, l2, mul_assoc]

/-! ## B. `H¹` profiles and their physical functions -/

/-- The multiplier `(1 + |ξ|)⁻¹`. -/
def invWeight (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := ((weight 1 ξ)⁻¹ : ℝ)

lemma norm_invWeight_le (ξ : EuclideanSpace ℝ (Fin d)) : ‖invWeight ξ‖ ≤ 1 := by
  rw [invWeight, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (weight_pos 1 ξ).le)]
  exact inv_le_one_of_one_le₀ (one_le_weight zero_le_one ξ)

lemma memLp_invWeight : MemLp (invWeight (d := d)) ⊤ volume :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp
    (measurable_weight 1).inv).aestronglyMeasurable 1 (ae_of_all _ norm_invWeight_le)

/-- Division of an `H¹` profile by `1 + |ξ|`, giving the Fourier transform `û`. -/
def lowerOne : Profile d →L[ℂ] Profile d := L2.scalarMultiplier memLp_invWeight

lemma lowerOne_apply_ae (F : Profile d) :
    ⇑(lowerOne F) =ᵐ[volume] fun ξ => invWeight ξ * F ξ :=
  L2.scalarMultiplier_apply_ae _ F

/-- The function `u = 𝓕⁻¹ (F / (1 + |ξ|))` of an `H¹` profile `F`. -/
def phys (F : Profile d) : Profile d := 𝓕⁻ (lowerOne F)

lemma fourier_phys (F : Profile d) : 𝓕 (phys F) = lowerOne F := fourier_fourierInv_eq _

/-! ## C. The product estimate -/

private lemma enorm_lowerOne_ae (F : Profile d) :
    ∀ᵐ η ∂volume, ‖lowerOne F η‖ₑ = ‖F η‖ₑ * ENNReal.ofReal (weight 1 η)⁻¹ := by
  filter_upwards [lowerOne_apply_ae F] with η h
  rw [h, eNorm_mul, invWeight, mul_comm, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (weight_pos 1 η).le)]

/-- The pointwise bound of the convolution `û ⋆ v̂`. -/
private lemma enorm_convolution_le (F G : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖∫ η, lowerOne F η * lowerOne G (ξ - η)‖ₑ ≤
      ∫⁻ η, ‖F η‖ₑ * ENNReal.ofReal (weight 1 η)⁻¹ *
        (‖G (ξ - η)‖ₑ * ENNReal.ofReal (weight 1 (ξ - η))⁻¹) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
  have hmp := ((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left
    ξ).quasiMeasurePreserving
  filter_upwards [enorm_lowerOne_ae F, hmp.ae (enorm_lowerOne_ae G)] with η h₁ h₂
  rw [eNorm_mul, h₁, h₂]

/-- **The product of two `H¹` functions in dimension at most three.**
`‖u v‖₂ ≤ K^{1/2} ‖u‖_{H¹} ‖v‖_{H¹}`. -/
lemma eLpNorm_phys_mul_le (hd : d < 4) (F G : Profile d) :
    MemLp (fun x => phys F x * phys G x) 2 volume ∧
      eLpNorm (fun x => phys F x * phys G x) 2 volume ≤
        fourConst d ^ (1 / 2 : ℝ) * ‖F‖ₑ * ‖G‖ₑ := by
  have hφ : Integrable (fun x => phys F x * phys G x) volume :=
    (Lp.memLp (phys F)).integrable_mul (Lp.memLp (phys G))
  set c : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => ∫ η, lowerOne F η * lowerOne G (ξ - η)
  have hc : 𝓕 (fun x => phys F x * phys G x) = c := by
    funext ξ
    rw [L2.fourier_mul, fourier_phys, fourier_phys]
  have hcont : Continuous c := by
    rw [← hc]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ
  have hbound : eLpNorm c 2 volume ≤ fourConst d ^ (1 / 2 : ℝ) * ‖F‖ₑ * ‖G‖ₑ := by
    rw [eLpNorm_two_eq_l2 hcont.aestronglyMeasurable]
    have hF := (Lp.stronglyMeasurable F).measurable.eNorm
    have hG := (Lp.stronglyMeasurable G).measurable.eNorm
    calc l2 (fun ξ => ‖c ξ‖ₑ)
        ≤ l2 (fun ξ => ∫⁻ η, ‖F η‖ₑ * ENNReal.ofReal (weight 1 η)⁻¹ *
          (‖G (ξ - η)‖ₑ * ENNReal.ofReal (weight 1 (ξ - η))⁻¹)) :=
          l2_mono (enorm_convolution_le F G)
      _ ≤ fourConst d ^ (1 / 2 : ℝ) * l2 (fun η => ‖F η‖ₑ) * l2 (fun η => ‖G η‖ₑ) :=
          l2_weighted_convolution_le hF hG
      _ = _ := by rw [l2_eq_ofReal_norm, l2_eq_ofReal_norm, ofReal_norm, ofReal_norm]
  have hlt : fourConst d ^ (1 / 2 : ℝ) * ‖F‖ₑ * ‖G‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (fourConst_lt_top hd).ne) eNorm_lt_top) eNorm_lt_top
  have hcL : MemLp c 2 volume := hbound.trans_lt hlt
  have hh : 𝓕 (fun x => phys F x * phys G x) =ᵐ[volume] ⇑(hcL.toLp c) := by
    rw [hc]
    exact hcL.coeFn_toLp.symm
  refine ⟨L2.memLp_two_of_fourier hφ hh, ?_⟩
  rw [L2.eLpNorm_two_of_fourier hφ hh, Lp.eNorm_def, eLpNorm_congr_ae hcL.coeFn_toLp]
  exact hbound

/-- **The Sobolev embedding `H¹ ⊂ L⁴` in dimension at most three.**
`‖u‖₄ ≤ K^{1/4} ‖u‖_{H¹}`. -/
theorem eLpNorm_phys_four_le (hd : d < 4) (F : Profile d) :
    eLpNorm (phys F) 4 volume ≤ fourConst d ^ (1 / 4 : ℝ) * ‖F‖ₑ := by
  have h := (eLpNorm_phys_mul_le hd F F).2
  have hsq : eLpNorm (fun x => phys F x * phys F x) 2 volume = eLpNorm (phys F) 4 volume ^ 2 := by
    have := eLpNorm_norm_rpow (μ := volume) (p := 2) (phys F)
      (Lp.aestronglyMeasurable (phys F)) (q := 2) (by norm_num)
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num] at this
    rw [← ENNReal.rpow_two, ← this]
    refine eLpNorm_congr_norm_ae
      ((Lp.aestronglyMeasurable (phys F)).mul (Lp.aestronglyMeasurable (phys F)))
      ((Lp.aestronglyMeasurable (phys F)).norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.rpow_two, sq]
  rw [hsq] at h
  have h2 : (fourConst d ^ (1 / 4 : ℝ) * ‖F‖ₑ) ^ 2 = fourConst d ^ (1 / 2 : ℝ) * ‖F‖ₑ * ‖F‖ₑ := by
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, sq]
    norm_num
    ring
  rw [← h2] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

end SobolevFour
