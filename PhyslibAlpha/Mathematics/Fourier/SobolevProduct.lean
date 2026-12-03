/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.MeasureTheory.ConvolutionYoung
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Sobolev algebra `Hˢ(ℝᵈ)` for `s > d / 2` on the Fourier side

Convolution of Fourier transforms is bounded on the weighted space `L²((1 + |ξ|)^{2s} dξ)`
when `2s > d`.

## i. Overview

A function `u` lies in `Hˢ` when its Fourier transform `f` satisfies `(1 + |ξ|)ˢ f ∈ L²`.
We work with the profile `F = (1 + |ξ|)ˢ f`, so `Hˢ` becomes the plain `L²(ℝᵈ)`. The product
`u v` corresponds to the convolution `f ⋆ g`, and in profiles to
`P(F, G)(ξ) = w(ξ) ∫ (F(η) / w(η)) (G(ξ - η) / w(ξ - η)) dη` with `w(ξ) = (1 + |ξ|)ˢ`.

The weight satisfies `w(ξ) ≤ 2ˢ (w(η) + w(ξ - η))`, which splits `|P(F, G)|` into two
convolutions, each of an `L²` function with an `L¹` function. Young's inequality bounds each
by the product of the norms. The `L¹` norm of `f = F / w` is at most `c_s ‖F‖₂` by the
Cauchy–Schwarz inequality, where `c_s² = ∫ (1 + |ξ|)^{-2s} dξ` is finite exactly when
`2s > d`. Together,
`‖P(F, G)‖₂ ≤ 2 · 2ˢ · c_s ‖F‖₂ ‖G‖₂`.

All estimates are stated for the moduli `‖F ξ‖ₑ` as extended nonnegative functions.

## ii. Key results

- `Sobolev.weight_le_add` : the weight is subadditive up to the factor `2ˢ`.
- `Sobolev.lintegral_inv_weight_mul_le` : the `L¹` norm of `F / w` is bounded by `c_s ‖F‖₂`.
- `Sobolev.l2_product_le` : the algebra estimate for the profile product.
- `Sobolev.l2_product_le_tame` : the tame estimate, linear in the high norm.

## iii. Table of contents

- A. The Sobolev weight
- B. Square norms and Young's inequality
- C. The algebra estimate
- D. The product on `L²` profiles
- E. Bilinearity
- F. Tame estimates

## iv. References

* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Lemma A.8.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ}

/-! ## A. The Sobolev weight -/

/-- The Sobolev weight `(1 + |ξ|)ˢ`. -/
def weight (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ξ‖) ^ s

lemma weight_pos (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 < weight s ξ :=
  Real.rpow_pos_of_pos (by positivity) s

@[fun_prop]
lemma measurable_weight (s : ℝ) : Measurable (weight (d := d) s) := by
  unfold weight
  fun_prop

/-- The weight of a sum is controlled by the weights of the summands. -/
lemma weight_le_add {s : ℝ} (hs : 0 ≤ s) (ξ η : EuclideanSpace ℝ (Fin d)) :
    weight s ξ ≤ 2 ^ s * (weight s η + weight s (ξ - η)) := by
  have h₁ : 1 + ‖ξ‖ ≤ 2 * max (1 + ‖η‖) (1 + ‖ξ - η‖) := by
    have := norm_le_norm_add_norm_sub' ξ η
    rw [norm_sub_rev] at this
    have := le_max_left (1 + ‖η‖) (1 + ‖ξ - η‖)
    have := le_max_right (1 + ‖η‖) (1 + ‖ξ - η‖)
    linarith [norm_sub_rev ξ η, norm_nonneg ξ]
  have h₂ : (1 + ‖ξ‖) ^ s ≤ 2 ^ s * max (1 + ‖η‖) (1 + ‖ξ - η‖) ^ s := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h₁ hs
  have h₃ : max (1 + ‖η‖) (1 + ‖ξ - η‖) ^ s ≤ weight s η + weight s (ξ - η) := by
    rcases le_total (1 + ‖η‖) (1 + ‖ξ - η‖) with h | h
    · rw [max_eq_right h]
      have := (weight_pos s η).le
      unfold weight at this ⊢
      linarith
    · rw [max_eq_left h]
      have := (weight_pos s (ξ - η)).le
      unfold weight at this ⊢
      linarith
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

/-- The square root of `∫ (1 + |ξ|)^{-2s} dξ`, the constant of the `L¹` bound. -/
def l1Const (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (weight s ξ)⁻¹ ^ 2) ^ (1 / 2 : ℝ)

lemma l1Const_lt_top {s : ℝ} (hs : (d : ℝ) < 2 * s) : l1Const (d := d) s < ∞ := by
  have hi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖) ^ (-(2 * s))) :=
    integrable_one_add_norm (by simpa [finrank_euclideanSpace_fin] using hs)
  have he : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (weight s ξ)⁻¹ ^ 2 = ENNReal.ofReal ((1 + ‖ξ‖) ^ (-(2 * s))) := by
    intro ξ
    rw [← ENNReal.ofReal_pow (by positivity [weight_pos s ξ]), weight,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  unfold l1Const
  simp only [he]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Integrable.lintegral_lt_top hi).ne

/-! ## B. Square norms and Young's inequality -/

/-- The `L²` norm of an extended nonnegative function. -/
def l2 {α : Type*} [MeasureSpace α] (a : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, a x ^ 2) ^ (1 / 2 : ℝ)

private lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma l2_const_mul {α : Type*} [MeasureSpace α] (c : ℝ≥0∞) {a : α → ℝ≥0∞}
    (ha : Measurable a) : l2 (fun x => c * a x) = c * l2 a := by
  unfold l2
  simp_rw [mul_pow]
  rw [lintegral_const_mul _ (ha.pow_const 2), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    rpow_half_sq]

lemma l2_mono {α : Type*} [MeasureSpace α] {a b : α → ℝ≥0∞} (h : ∀ x, a x ≤ b x) :
    l2 a ≤ l2 b :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => pow_le_pow_left₀ zero_le (h x) 2)
    (by norm_num)

lemma l2_add_le {α : Type*} [MeasureSpace α] {a b : α → ℝ≥0∞} (ha : AEMeasurable a)
    (hb : AEMeasurable b) : l2 (fun x => a x + b x) ≤ l2 a + l2 b := by
  have h := ENNReal.lintegral_Lp_add_le ha hb (p := 2) (by norm_num)
  simpa only [l2, Pi.add_apply, ENNReal.rpow_two] using h

/-- Young's inequality `‖a ⋆ b‖₂ ≤ ‖a‖₁ ‖b‖₂` on `ℝᵈ`. -/
lemma l2_convolution_le {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) : l2 (fun x => ∫⁻ y, a y * b (x - y)) ≤ (∫⁻ y, a y) * l2 b := by
  have h := ENNReal.lintegral_sq_convolution_le (μ := volume) ha hb
  calc l2 (fun x => ∫⁻ y, a y * b (x - y))
      ≤ ((∫⁻ y, a y) ^ 2 * ∫⁻ x, b x ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, l2]

/-- Young's inequality `‖b ⋆ a‖₂ ≤ ‖a‖₁ ‖b‖₂`, with the square-integrable factor first. -/
lemma l2_convolution_le' {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) : l2 (fun x => ∫⁻ y, b y * a (x - y)) ≤ (∫⁻ y, a y) * l2 b := by
  have hswap : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, b y * a (x - y) = ∫⁻ y, a y * b (x - y) := fun x => by
    rw [← lintegral_sub_left_eq_self (fun y => a y * b (x - y)) x]
    simp only [sub_sub_cancel, mul_comm]
  simp only [hswap]
  exact l2_convolution_le ha hb

/-- The Cauchy–Schwarz bound for the `L¹` norm of `F / w`. -/
lemma lintegral_inv_weight_mul_le (s : ℝ) {b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hb : Measurable b) :
    ∫⁻ ξ, ENNReal.ofReal (weight s ξ)⁻¹ * b ξ ≤ l1Const (d := d) s * l2 b := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun ξ => ENNReal.ofReal (weight s ξ)⁻¹) (g := b)
    (by fun_prop) hb.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two, l1Const, l2] using h

/-! ## C. The algebra estimate -/

/-- The product of two `Hˢ` profiles: the profile of the product of the functions. -/
def product (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (weight s ξ : ℂ) * ∫ η, (F η / weight s η) * (G (ξ - η) / weight s (ξ - η))

/-- The modulus of `F / w`. -/
private def quot (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((weight s ξ)⁻¹ * ‖F ξ‖)

private lemma quot_eq (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    quot s F ξ = ENNReal.ofReal (weight s ξ)⁻¹ * ‖F ξ‖ₑ := by
  rw [quot, ENNReal.ofReal_mul (inv_nonneg.2 (weight_pos s ξ).le), ofReal_norm]

private lemma measurable_quot (s : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) : Measurable (quot s F) := by
  have := hF.measurable
  unfold quot
  fun_prop

private lemma weight_mul_quot (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ENNReal.ofReal (weight s ξ) * quot s F ξ = ‖F ξ‖ₑ := by
  rw [quot, ← ENNReal.ofReal_mul (weight_pos s ξ).le, ← mul_assoc,
    mul_inv_cancel₀ (weight_pos s ξ).ne', one_mul, ofReal_norm]

private lemma enorm_product_le (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖product s F G ξ‖ₑ ≤ ENNReal.ofReal (weight s ξ) * ∫⁻ η, quot s F η * quot s G (ξ - η) := by
  have hw : ‖(weight s ξ : ℂ)‖ₑ = ENNReal.ofReal (weight s ξ) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (weight_pos s ξ).le]
  rw [product, eNorm_mul, hw]
  refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun η => le_of_eq ?_)) _
  rw [← ofReal_norm, quot, quot, ← ENNReal.ofReal_mul (by positivity [weight_pos s η])]
  congr 1
  rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos s η).le, Real.norm_of_nonneg (weight_pos s (ξ - η)).le]
  ring

private lemma weight_mul_convolution_le {s : ℝ} (hs : 0 ≤ s)
    {a c : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a) (hc : Measurable c)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (weight s ξ) * ∫⁻ η, a η * c (ξ - η) ≤
      ENNReal.ofReal (2 ^ s) * ((∫⁻ η, ENNReal.ofReal (weight s η) * a η * c (ξ - η)) +
        ∫⁻ η, a η * (ENNReal.ofReal (weight s (ξ - η)) * c (ξ - η))) := by
  have hc' : Measurable fun η => c (ξ - η) := hc.comp (measurable_const.sub measurable_id)
  have hX : Measurable fun η => ENNReal.ofReal (weight s η) * a η * c (ξ - η) :=
    ((measurable_weight s).ennreal_ofReal.mul ha).mul hc'
  have hw (η : EuclideanSpace ℝ (Fin d)) : ENNReal.ofReal (weight s ξ) ≤
      ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal (weight s η) +
        ENNReal.ofReal (weight s (ξ - η))) := by
    rw [← ENNReal.ofReal_add (weight_pos s η).le (weight_pos s (ξ - η)).le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (weight_le_add hs ξ η)
  calc ENNReal.ofReal (weight s ξ) * ∫⁻ η, a η * c (ξ - η)
      = ∫⁻ η, ENNReal.ofReal (weight s ξ) * (a η * c (ξ - η)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ η, ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal (weight s η) * a η * c (ξ - η) +
          a η * (ENNReal.ofReal (weight s (ξ - η)) * c (ξ - η))) := by
        refine lintegral_mono fun η => (mul_le_mul_left (hw η) _).trans_eq ?_
        ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hX]

/-- The convolution of the moduli of `F / w` and `G / w`. -/
private def kernel (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℝ≥0∞ :=
  ∫⁻ η, quot s F η * quot s G (ξ - η)

/-- The two convolutions obtained by splitting the weight. -/
private def split (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℝ≥0∞ :=
  (∫⁻ η, ‖F η‖ₑ * quot s G (ξ - η)) + ∫⁻ η, quot s F η * ‖G (ξ - η)‖ₑ

private lemma weight_mul_kernel_le {s : ℝ} (hs : 0 ≤ s) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) (ξ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (weight s ξ) * kernel s F G ξ ≤ ENNReal.ofReal (2 ^ s) * split s F G ξ :=
  (weight_mul_convolution_le hs (measurable_quot s hF) (measurable_quot s hG) ξ).trans_eq
    (by simp only [split, weight_mul_quot])

private lemma measurable_split (s : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) : Measurable (split s F G) :=
  (ENNReal.measurable_convolution_integrand hF.measurable.eNorm
      (measurable_quot s hG)).lintegral_prod_right'.add
    (ENNReal.measurable_convolution_integrand (measurable_quot s hF)
      hG.measurable.eNorm).lintegral_prod_right'

private lemma l2_split_le (s : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    l2 (split s F G) ≤
      2 * l1Const (d := d) s * l2 (fun ξ => ‖F ξ‖ₑ) * l2 (fun ξ => ‖G ξ‖ₑ) := by
  have hqF := measurable_quot s hF
  have hqG := measurable_quot s hG
  have heF : Measurable fun ξ => ‖F ξ‖ₑ := hF.measurable.eNorm
  have heG : Measurable fun ξ => ‖G ξ‖ₑ := hG.measurable.eNorm
  have hqF' : ∫⁻ ξ, quot s F ξ ≤ l1Const (d := d) s * l2 (fun ξ => ‖F ξ‖ₑ) := by
    simpa only [quot_eq] using lintegral_inv_weight_mul_le s heF
  have hqG' : ∫⁻ ξ, quot s G ξ ≤ l1Const (d := d) s * l2 (fun ξ => ‖G ξ‖ₑ) := by
    simpa only [quot_eq] using lintegral_inv_weight_mul_le s heG
  calc l2 (split s F G)
      ≤ l2 (fun ξ => ∫⁻ η, ‖F η‖ₑ * quot s G (ξ - η)) +
          l2 (fun ξ => ∫⁻ η, quot s F η * ‖G (ξ - η)‖ₑ) :=
        l2_add_le
          (ENNReal.measurable_convolution_integrand heF hqG).lintegral_prod_right'.aemeasurable
          (ENNReal.measurable_convolution_integrand hqF heG).lintegral_prod_right'.aemeasurable
    _ ≤ l1Const (d := d) s * l2 (fun ξ => ‖G ξ‖ₑ) * l2 (fun ξ => ‖F ξ‖ₑ) +
          l1Const (d := d) s * l2 (fun ξ => ‖F ξ‖ₑ) * l2 (fun ξ => ‖G ξ‖ₑ) :=
        add_le_add ((l2_convolution_le' hqG heF).trans (mul_le_mul_left hqG' _))
          ((l2_convolution_le hqF heG).trans (mul_le_mul_left hqF' _))
    _ = _ := by ring

/-- **The algebra estimate.** For `2s > d`, the profile product is bounded on `L²`:
`‖P(F, G)‖₂ ≤ 2 · 2ˢ · c_s ‖F‖₂ ‖G‖₂`. -/
lemma l2_product_le {s : ℝ} (hs : 0 ≤ s) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    l2 (fun ξ => ‖product s F G ξ‖ₑ) ≤
      ENNReal.ofReal (2 ^ s) * (2 * l1Const (d := d) s) * l2 (fun ξ => ‖F ξ‖ₑ) *
        l2 (fun ξ => ‖G ξ‖ₑ) := by
  calc l2 (fun ξ => ‖product s F G ξ‖ₑ)
      ≤ l2 (fun ξ => ENNReal.ofReal (2 ^ s) * split s F G ξ) :=
        l2_mono fun ξ => (enorm_product_le s F G ξ).trans (weight_mul_kernel_le hs hF hG ξ)
    _ = ENNReal.ofReal (2 ^ s) * l2 (split s F G) := l2_const_mul _ (measurable_split s hF hG)
    _ ≤ ENNReal.ofReal (2 ^ s) *
          (2 * l1Const (d := d) s * l2 (fun ξ => ‖F ξ‖ₑ) * l2 (fun ξ => ‖G ξ‖ₑ)) :=
        mul_le_mul_right (l2_split_le s hF hG) _
    _ = _ := by ring

/-! ## D. The product on `L²` profiles -/

/-- A Sobolev exponent `s` with `2s > d`, for which `Hˢ(ℝᵈ)` is an algebra. -/
structure Index (d : ℕ) where
  /-- The exponent. -/
  s : ℝ
  /-- The exponent is nonnegative. -/
  nonneg : 0 ≤ s
  /-- The exponent exceeds half the dimension. -/
  half_dim_lt : (d : ℝ) < 2 * s

/-- The space of `Hˢ` profiles `(1 + |ξ|)ˢ f̂`, which is `L²(ℝᵈ)`. -/
abbrev Profile (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

lemma eLpNorm_two_eq_l2 {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume = l2 (fun ξ => ‖f ξ‖ₑ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp [l2]

lemma l2_eq_ofReal_norm (F : Profile d) : l2 (fun ξ => ‖F ξ‖ₑ) = ENNReal.ofReal ‖F‖ := by
  rw [← eLpNorm_two_eq_l2 (Lp.aestronglyMeasurable F), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- The constant `2 · 2ˢ · c_s` of the algebra estimate. -/
def Index.const (σ : Index d) : ℝ := 2 ^ σ.s * (2 * (l1Const (d := d) σ.s).toReal)

lemma Index.const_nonneg (σ : Index d) : 0 ≤ σ.const := by
  unfold Index.const
  positivity

private lemma l2_product_le_const (σ : Index d) (F G : Profile d) :
    l2 (fun ξ => ‖product σ.s F G ξ‖ₑ) ≤ ENNReal.ofReal (σ.const * ‖F‖ * ‖G‖) := by
  refine (l2_product_le σ.nonneg (Lp.stronglyMeasurable F) (Lp.stronglyMeasurable G)).trans_eq ?_
  have h1 : (0 : ℝ) ≤ 2 ^ σ.s := by positivity
  have h2 : 0 ≤ (l1Const (d := d) σ.s).toReal := ENNReal.toReal_nonneg
  rw [l2_eq_ofReal_norm, l2_eq_ofReal_norm, Index.const, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (l1Const_lt_top σ.half_dim_lt).ne]

private lemma stronglyMeasurable_product (s : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    StronglyMeasurable (product s F G) := by
  have hw : StronglyMeasurable fun ξ : EuclideanSpace ℝ (Fin d) => (weight s ξ : ℂ) :=
    (Complex.measurable_ofReal.comp (measurable_weight s)).stronglyMeasurable
  have hF' : StronglyMeasurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      F z.2 / weight s z.2 := (hF.comp_measurable measurable_snd).div
    (hw.comp_measurable measurable_snd)
  have hG' : StronglyMeasurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      G (z.1 - z.2) / weight s (z.1 - z.2) := (hG.comp_measurable measurable_sub).div
    (hw.comp_measurable measurable_sub)
  exact hw.mul (hF'.mul hG').integral_prod_right'

lemma memLp_product (σ : Index d) (F G : Profile d) : MemLp (product σ.s F G) 2 volume := by
  have hm := (stronglyMeasurable_product σ.s (Lp.stronglyMeasurable F)
    (Lp.stronglyMeasurable G)).aestronglyMeasurable (μ := volume)
  rw [memLp_iff, eLpNorm_two_eq_l2 hm]
  exact (l2_product_le_const σ F G).trans_lt ENNReal.ofReal_lt_top

/-- The product of two `Hˢ` profiles as an element of `L²`. -/
def productLp (σ : Index d) (F G : Profile d) : Profile d := (memLp_product σ F G).toLp _

/-- **The algebra estimate on profiles.** `‖P(F, G)‖ ≤ C ‖F‖ ‖G‖` with `C = 2 · 2ˢ · c_s`. -/
lemma norm_productLp_le (σ : Index d) (F G : Profile d) :
    ‖productLp σ F G‖ ≤ σ.const * ‖F‖ * ‖G‖ := by
  rw [productLp, Lp.norm_toLp, eLpNorm_two_eq_l2
    ((stronglyMeasurable_product σ.s (Lp.stronglyMeasurable F)
    (Lp.stronglyMeasurable G)).aestronglyMeasurable (μ := volume))]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity [σ.const_nonneg]) ?_
  exact l2_product_le_const σ F G

/-! ## E. Bilinearity -/

lemma one_le_weight {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) : 1 ≤ weight s ξ :=
  Real.one_le_rpow (by linarith [norm_nonneg ξ]) hs

/-- The integrand of the profile product. -/
private def integrand (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ℂ :=
  F η / weight s η * (G (ξ - η) / weight s (ξ - η))

private lemma enorm_integrand (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ‖integrand s F G ξ η‖ₑ = quot s F η * quot s G (ξ - η) := by
  rw [integrand, ← ofReal_norm, quot, quot, ← ENNReal.ofReal_mul (by positivity [weight_pos s η])]
  congr 1
  rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos s η).le, Real.norm_of_nonneg (weight_pos s (ξ - η)).le]
  ring

private lemma l2_split_lt_top (σ : Index d) (F G : Profile d) : l2 (split σ.s F G) < ⊤ := by
  refine (l2_split_le σ.s (Lp.stronglyMeasurable F) (Lp.stronglyMeasurable G)).trans_lt ?_
  rw [l2_eq_ofReal_norm, l2_eq_ofReal_norm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
    (l1Const_lt_top σ.half_dim_lt)) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

private lemma ae_kernel_lt_top (σ : Index d) (F G : Profile d) :
    ∀ᵐ ξ, kernel σ.s F G ξ < ⊤ := by
  have hS := measurable_split σ.s (Lp.stronglyMeasurable F) (Lp.stronglyMeasurable G)
  have hfin : ∫⁻ ξ, split σ.s F G ξ ^ 2 ≠ ⊤ := by
    have h := l2_split_lt_top σ F G
    rw [l2, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h
    exact h.ne
  filter_upwards [ae_lt_top (hS.pow_const 2) hfin] with ξ hξ
  have hsplit : split σ.s F G ξ < ⊤ :=
    lt_top_iff_ne_top.2 fun h => by simp [h] at hξ
  calc kernel σ.s F G ξ ≤ ENNReal.ofReal (weight σ.s ξ) * kernel σ.s F G ξ :=
        le_mul_of_one_le_left zero_le (by simpa using one_le_weight σ.nonneg ξ)
    _ ≤ ENNReal.ofReal (2 ^ σ.s) * split σ.s F G ξ :=
        weight_mul_kernel_le σ.nonneg (Lp.stronglyMeasurable F) (Lp.stronglyMeasurable G) ξ
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsplit

private lemma ae_integrable (σ : Index d) (F G : Profile d) :
    ∀ᵐ ξ, Integrable (integrand σ.s F G ξ) := by
  filter_upwards [ae_kernel_lt_top σ F G] with ξ hξ
  have hw : StronglyMeasurable fun ξ : EuclideanSpace ℝ (Fin d) => (weight σ.s ξ : ℂ) :=
    (Complex.measurable_ofReal.comp (measurable_weight σ.s)).stronglyMeasurable
  have hG : StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) => (G : _ → ℂ) (ξ - η) :=
    (Lp.stronglyMeasurable G).comp_measurable (measurable_const.sub measurable_id)
  refine ⟨((Lp.stronglyMeasurable F).div hw).mul (hG.div (hw.comp_measurable
    (measurable_const.sub measurable_id))) |>.aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, enorm_integrand, kernel] using hξ

private lemma product_eq_integral (s : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    product s F G ξ = (weight s ξ : ℂ) * ∫ η, integrand s F G ξ η := rfl

lemma productLp_sub_left (σ : Index d) (F F' G : Profile d) :
    productLp σ (F - F') G = productLp σ F G - productLp σ F' G := by
  rw [productLp, productLp, productLp, ← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_integrable σ F G, ae_integrable σ F' G] with ξ h₁ h₂
  rw [Pi.sub_apply, product_eq_integral, product_eq_integral, product_eq_integral, ← mul_sub,
    ← integral_sub h₁ h₂]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F F'] with η hη
  simp only [integrand, hη, Pi.sub_apply, Pi.sub_apply]
  ring

lemma productLp_sub_right (σ : Index d) (F G G' : Profile d) :
    productLp σ F (G - G') = productLp σ F G - productLp σ F G' := by
  rw [productLp, productLp, productLp, ← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [ae_integrable σ F G, ae_integrable σ F G'] with ξ h₁ h₂
  rw [Pi.sub_apply, product_eq_integral, product_eq_integral, product_eq_integral, ← mul_sub,
    ← integral_sub h₁ h₂]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae
    (Lp.coeFn_sub G G')] with η hη
  simp only [integrand, hη, Pi.sub_apply]
  ring

/-- The product is locally Lipschitz: `‖P(F, G) - P(F', G')‖ ≤ C (‖F - F'‖ ‖G‖ + ‖F'‖ ‖G - G'‖)`. -/
lemma norm_productLp_sub_le (σ : Index d) (F F' G G' : Profile d) :
    ‖productLp σ F G - productLp σ F' G'‖ ≤
      σ.const * (‖F - F'‖ * ‖G‖ + ‖F'‖ * ‖G - G'‖) := by
  have h : productLp σ F G - productLp σ F' G' =
      productLp σ (F - F') G + productLp σ F' (G - G') := by
    rw [productLp_sub_left, productLp_sub_right]
    abel
  rw [h, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [mul_assoc] using norm_productLp_le σ (F - F') G
  · simpa [mul_assoc] using norm_productLp_le σ F' (G - G')

lemma productLp_add_left (σ : Index d) (F F' G : Profile d) :
    productLp σ (F + F') G = productLp σ F G + productLp σ F' G := by
  have h := productLp_sub_left σ (F + F') F' G
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

lemma productLp_add_right (σ : Index d) (F G G' : Profile d) :
    productLp σ F (G + G') = productLp σ F G + productLp σ F G' := by
  have h := productLp_sub_right σ F (G + G') G'
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

lemma productLp_smul_left (σ : Index d) (c : ℂ) (F G : Profile d) :
    productLp σ (c • F) G = c • productLp σ F G := by
  rw [productLp, productLp, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun ξ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, product_eq_integral, product_eq_integral, mul_left_comm,
    ← integral_const_mul (μ := volume) c]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c F] with η hη
  simp only [integrand, hη, Pi.smul_apply, smul_eq_mul]
  ring

lemma productLp_smul_right (σ : Index d) (c : ℂ) (F G : Profile d) :
    productLp σ F (c • G) = c • productLp σ F G := by
  rw [productLp, productLp, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun ξ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, product_eq_integral, product_eq_integral, mul_left_comm,
    ← integral_const_mul (μ := volume) c]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae
    (Lp.coeFn_smul c G)] with η hη
  simp only [integrand, hη, Pi.smul_apply, smul_eq_mul]
  ring

/-- The profile product as a bounded bilinear map. -/
def productCLM (σ : Index d) : Profile d →L[ℂ] Profile d →L[ℂ] Profile d :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (productLp σ) (productLp_add_left σ) (productLp_smul_left σ)
      (productLp_add_right σ) (productLp_smul_right σ))
    σ.const (norm_productLp_le σ)

@[simp] lemma productCLM_apply (σ : Index d) (F G : Profile d) :
    productCLM σ F G = productLp σ F G := rfl

/-! ## F. Tame estimates -/

/-- The `Hᵗ` profile `(wₜ / wₛ) F` of an `Hˢ` profile `F`. -/
def lowerFun (s t : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((weight t ξ / weight s ξ : ℝ) : ℂ) * F ξ

/-- The modulus of the `Hᵗ` profile `(wₜ / wₛ) F`. -/
def lower (s t : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (weight t ξ / weight s ξ) * ‖F ξ‖ₑ

lemma enorm_lowerFun (s t : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖lowerFun s t F ξ‖ₑ = lower s t F ξ := by
  rw [lowerFun, lower, eNorm_mul]
  congr 1
  rw [← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (weight_pos t ξ).le (weight_pos s ξ).le)]

lemma measurable_lower (s t : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : StronglyMeasurable F) :
    Measurable (lower s t F) :=
  ((measurable_weight t).div (measurable_weight s)).ennreal_ofReal.mul hF.measurable.eNorm

lemma stronglyMeasurable_lowerFun (s t : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) : StronglyMeasurable (lowerFun s t F) :=
  (Complex.measurable_ofReal.comp ((measurable_weight t).div
    (measurable_weight s))).stronglyMeasurable.mul hF

lemma lower_le {s t : ℝ} (hst : t ≤ s) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : lower s t F ξ ≤ ‖F ξ‖ₑ := by
  refine (mul_le_mul_left (ENNReal.ofReal_le_one.2 ?_) _).trans_eq (one_mul _)
  rw [div_le_one (weight_pos s ξ)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hst

private lemma quot_eq_lower (s t : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    quot s F ξ = ENNReal.ofReal (weight t ξ)⁻¹ * lower s t F ξ := by
  have h1 := (weight_pos t ξ).ne'
  have h2 := (weight_pos s ξ).ne'
  rw [quot_eq, lower, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (weight_pos t ξ).le),
    show (weight t ξ)⁻¹ * (weight t ξ / weight s ξ) = (weight s ξ)⁻¹ by field_simp]

/-- The `L¹` norm of `F / wₛ` is bounded by `cₜ` times the `Hᵗ` norm. -/
private lemma lintegral_quot_le (s t : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) :
    ∫⁻ ξ, quot s F ξ ≤ l1Const (d := d) t * l2 (lower s t F) := by
  rw [lintegral_congr fun ξ => quot_eq_lower s t F ξ]
  exact lintegral_inv_weight_mul_le t (measurable_lower s t hF)

private lemma l2_split_le_tame (s t : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    l2 (split s F G) ≤ l1Const (d := d) t *
      (l2 (fun ξ => ‖F ξ‖ₑ) * l2 (lower s t G) + l2 (lower s t F) * l2 (fun ξ => ‖G ξ‖ₑ)) := by
  have hqF := measurable_quot s hF
  have hqG := measurable_quot s hG
  have heF : Measurable fun ξ => ‖F ξ‖ₑ := hF.measurable.eNorm
  have heG : Measurable fun ξ => ‖G ξ‖ₑ := hG.measurable.eNorm
  have hqF' : ∫⁻ ξ, quot s F ξ ≤ l1Const (d := d) t * l2 (lower s t F) :=
    lintegral_quot_le s t hF
  have hqG' : ∫⁻ ξ, quot s G ξ ≤ l1Const (d := d) t * l2 (lower s t G) :=
    lintegral_quot_le s t hG
  calc l2 (split s F G)
      ≤ l2 (fun ξ => ∫⁻ η, ‖F η‖ₑ * quot s G (ξ - η)) +
          l2 (fun ξ => ∫⁻ η, quot s F η * ‖G (ξ - η)‖ₑ) :=
        l2_add_le
          (ENNReal.measurable_convolution_integrand heF hqG).lintegral_prod_right'.aemeasurable
          (ENNReal.measurable_convolution_integrand hqF heG).lintegral_prod_right'.aemeasurable
    _ ≤ l1Const (d := d) t * l2 (lower s t G) * l2 (fun ξ => ‖F ξ‖ₑ) +
          l1Const (d := d) t * l2 (lower s t F) * l2 (fun ξ => ‖G ξ‖ₑ) :=
        add_le_add ((l2_convolution_le' hqG heF).trans (mul_le_mul_left hqG' _))
          ((l2_convolution_le hqF heG).trans (mul_le_mul_left hqF' _))
    _ = _ := by ring

/-- **The tame product estimate.** For `0 ≤ s` and any `t` with `2t > d`,
`‖P(F, G)‖ₛ ≤ 2ˢ cₜ (‖F‖ₛ ‖G‖ₜ + ‖F‖ₜ ‖G‖ₛ)`, linear in the high norm. -/
lemma l2_product_le_tame {s : ℝ} (hs : 0 ≤ s) (t : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    l2 (fun ξ => ‖product s F G ξ‖ₑ) ≤ ENNReal.ofReal (2 ^ s) * l1Const (d := d) t *
      (l2 (fun ξ => ‖F ξ‖ₑ) * l2 (lower s t G) + l2 (lower s t F) * l2 (fun ξ => ‖G ξ‖ₑ)) := by
  calc l2 (fun ξ => ‖product s F G ξ‖ₑ)
      ≤ l2 (fun ξ => ENNReal.ofReal (2 ^ s) * split s F G ξ) :=
        l2_mono fun ξ => (enorm_product_le s F G ξ).trans (weight_mul_kernel_le hs hF hG ξ)
    _ = ENNReal.ofReal (2 ^ s) * l2 (split s F G) := l2_const_mul _ (measurable_split s hF hG)
    _ ≤ ENNReal.ofReal (2 ^ s) * (l1Const (d := d) t *
          (l2 (fun ξ => ‖F ξ‖ₑ) * l2 (lower s t G) +
            l2 (lower s t F) * l2 (fun ξ => ‖G ξ‖ₑ))) :=
        mul_le_mul_right (l2_split_le_tame s t hF hG) _
    _ = _ := by ring

/-- Lowering commutes with the product: `(wₜ / wₛ) P_s(F, G) = P_t((wₜ / wₛ) F, (wₜ / wₛ) G)`. -/
lemma lowerFun_product (s t : ℝ) (F G : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    lowerFun s t (product s F G) ξ = product t (lowerFun s t F) (lowerFun s t G) ξ := by
  have h (η : EuclideanSpace ℝ (Fin d)) (H : EuclideanSpace ℝ (Fin d) → ℂ) :
      lowerFun s t H η / (weight t η : ℂ) = H η / weight s η := by
    have h1 : (weight t η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos t η).ne'
    have h2 : (weight s η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos s η).ne'
    rw [lowerFun]
    push_cast
    field_simp
  have h1 : (weight t ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos t ξ).ne'
  have h2 : (weight s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos s ξ).ne'
  rw [lowerFun]
  simp only [product, h]
  push_cast
  field_simp

/-- **The low norm of a product.** `‖P_s(F, G)‖ₜ ≤ 2 · 2ᵗ cₜ ‖F‖ₜ ‖G‖ₜ`. -/
lemma l2_lower_product_le {t : ℝ} (ht : 0 ≤ t) (s : ℝ) {F G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) :
    l2 (lower s t (product s F G)) ≤ ENNReal.ofReal (2 ^ t) * (2 * l1Const (d := d) t) *
      l2 (lower s t F) * l2 (lower s t G) := by
  have h := l2_product_le ht (stronglyMeasurable_lowerFun s t hF)
    (stronglyMeasurable_lowerFun s t hG)
  simp only [← lowerFun_product, enorm_lowerFun] at h
  exact h

end Sobolev
