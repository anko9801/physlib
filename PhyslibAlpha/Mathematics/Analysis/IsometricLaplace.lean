/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Analysis.IsometricEvolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Laplace transforms of perturbed isometric evolutions

The Laplace transform turns the Duhamel formula into the resolvent equation.

## i. Overview

For a strongly continuous isometric group `F` the Laplace transform
`A y = ∫₀^∞ e^{-r t} F_t y dt` is a bounded operator of norm at most `r⁻¹`, the resolvent of
the generator of the group. The Laplace transform of a convolution `∫₀^t F_{t-s} f(s) ds` is
`A` applied to the Laplace transform of `f`, by Fubini's theorem on the triangle `s < t`.

Applied to the Duhamel formula `u t = F_t a + ∫₀^t F_{t-s} D (u s) ds` of a bounded
perturbation `D`, it gives the resolvent equation `û = A a + A D û` for the Laplace transform
`û` of the mild solution, once the rate exceeds the growth rate `‖D‖`.

## ii. Key results

- `IsometricGroup.laplace` : the Laplace transform of the free group.
- `IsometricGroup.integral_exp_smul_convolution` : the Laplace transform of a convolution.
- `IsometricEvolution.laplaceOrbit_eq` : the resolvent equation for the mild solution.
- `IsometricEvolution.resolvent` : the Laplace transform of the perturbed evolution.
- `IsometricEvolution.resolvent_eq_add` : the second resolvent identity.

## iii. Table of contents

- A. Exponentially weighted integrals
- B. The Laplace transform of the free group
- C. Convolutions
- D. The resolvent equation of a bounded perturbation
- E. The resolvent of a bounded perturbation

## iv. References

K.-J. Engel and R. Nagel, *One-parameter semigroups for linear evolution equations*,
Springer (2000), §II.1 and §III.1.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## A. Exponentially weighted integrals -/

lemma exp_mul_mul_exp_mul_eq (r ω t : ℝ) :
    Real.exp (-r * t) * Real.exp (ω * t) = Real.exp (-(r - ω) * t) := by
  rw [← Real.exp_add]; ring_nf

/-- A continuous function of exponential growth rate `ω` has a Laplace transform at every rate
`r > ω`. -/
lemma integrableOn_exp_smul_of_norm_le {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {C ω r : ℝ}
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (ω * t)) (hr : ω < r) :
    IntegrableOn (fun t => Real.exp (-r * t) • f t) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hr)).const_mul C) ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hf.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-r * t) * ‖f t‖ ≤ Real.exp (-r * t) * (C * Real.exp (ω * t)) := by
          gcongr; exact hb t (le_of_lt ht)
      _ = C * Real.exp (-(r - ω) * t) := by rw [mul_left_comm, exp_mul_mul_exp_mul_eq]

/-! ## B. The Laplace transform of the free group -/

namespace IsometricGroup

variable (g : IsometricGroup E)

lemma continuous_free_apply (y : E) : Continuous fun t => g.free t y :=
  g.free_joint.comp (continuous_id.prodMk continuous_const)

lemma integrableOn_laplace {r : ℝ} (hr : 0 < r) (y : E) :
    IntegrableOn (fun t => Real.exp (-r * t) • g.free t y) (Ioi 0) :=
  integrableOn_exp_smul_of_norm_le (C := ‖y‖) (ω := 0) (g.continuous_free_apply y).continuousOn
    (fun t _ => by rw [g.free_norm, zero_mul, Real.exp_zero, mul_one]) hr

end IsometricGroup

lemma norm_integral_exp_smul_le {r : ℝ} (hr : 0 < r) {f : ℝ → E} {M : ℝ}
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ M) :
    ‖∫ t in Ioi 0, Real.exp (-r * t) • f t‖ ≤ r⁻¹ * M := by
  have hexp : ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]; simp
  calc ‖∫ t in Ioi 0, Real.exp (-r * t) • f t‖ ≤ ∫ t in Ioi 0, Real.exp (-r * t) * M :=
        norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hr).mul_const M)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hf t ht) (Real.exp_pos _).le)
    _ = r⁻¹ * M := by rw [integral_mul_const, hexp]

namespace IsometricGroup

variable (g : IsometricGroup E)

variable [CompleteSpace E]

/-- The Laplace transform `y ↦ ∫₀^∞ e^{-r t} F_t y dt` of the free group, the resolvent of its
generator at the rate `r`. -/
@[expose] def laplace {r : ℝ} (hr : 0 < r) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun y => ∫ t in Ioi 0, Real.exp (-r * t) • g.free t y
      map_add' := fun y z => by
        simp only [map_add, smul_add]
        exact integral_add (g.integrableOn_laplace hr y) (g.integrableOn_laplace hr z)
      map_smul' := fun c y => by
        simp only [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c _ }
    r⁻¹ fun y => norm_integral_exp_smul_le hr fun t _ => (g.free_norm t y).le

omit [CompleteSpace E] in
lemma laplace_apply {r : ℝ} (hr : 0 < r) (y : E) :
    g.laplace hr y = ∫ t in Ioi 0, Real.exp (-r * t) • g.free t y := rfl

omit [CompleteSpace E] in
lemma norm_laplace_le {r : ℝ} (hr : 0 < r) (y : E) : ‖g.laplace hr y‖ ≤ r⁻¹ * ‖y‖ :=
  norm_integral_exp_smul_le hr fun t _ => (g.free_norm t y).le

/-- A functional invariant under the free group sees the Laplace transform as division by the
rate. -/
lemma map_laplace (φ : E →L[ℝ] ℝ) (hφ : ∀ t y, φ (g.free t y) = φ y) {r : ℝ} (hr : 0 < r)
    (y : E) : φ (g.laplace hr y) = r⁻¹ * φ y := by
  rw [laplace_apply, ← φ.integral_comp_comm (g.integrableOn_laplace hr y)]
  simp only [map_smul, smul_eq_mul, hφ]
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  simp

/-! ## C. Convolutions -/

/-- The integrand of the Laplace transform of a convolution, on the triangle `s < t`. -/
def convolutionKernel (r : ℝ) (f : ℝ → E) (t s : ℝ) : E :=
  if s < t then Real.exp (-r * t) • g.free (t - s) (f s) else 0

omit [CompleteSpace E] in
lemma integral_convolutionKernel_left {r : ℝ} (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi 0, g.convolutionKernel r f t s =
      Real.exp (-r * t) • ∫ s in 0..t, g.free (t - s) (f s) := by
  have h : (fun s => g.convolutionKernel r f t s) =
      (Iio t).indicator fun s => Real.exp (-r * t) • g.free (t - s) (f s) := by
    funext s; simp only [convolutionKernel, indicator_apply, mem_Iio]
  rw [h, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

omit [CompleteSpace E] in
lemma integral_convolutionKernel_right {r : ℝ} (hr : 0 < r) (f : ℝ → E) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi 0, g.convolutionKernel r f t s = Real.exp (-r * s) • g.laplace hr (f s) := by
  have h : (fun t => g.convolutionKernel r f t s) =
      (Ioi s).indicator fun t => Real.exp (-r * t) • g.free (t - s) (f s) := by
    funext t; simp only [convolutionKernel, indicator_apply, mem_Ioi]
  rw [h, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hs.le,
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) _ s, laplace_apply,
    ← integral_smul, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext u
  simp only [indicator_apply, mem_Ioi, lt_add_iff_pos_left, add_sub_cancel_right, smul_smul,
    ← Real.exp_add]
  split_ifs <;> first | rfl | (congr 2; ring)

omit [CompleteSpace E] in
lemma integrable_convolutionKernel {r : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Ici 0))
    {C ω : ℝ} (hω : 0 ≤ ω) (hωr : ω < r) (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (ω * t)) :
    Integrable (Function.uncurry (g.convolutionKernel r f))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set δ := (r - ω) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0 le_rfl); rwa [mul_zero, Real.exp_zero, mul_one] at this
  have hG : Integrable (fun p : ℝ × ℝ => (C * Real.exp (-δ * p.1)) * Real.exp (-δ * p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    ((exp_neg_integrableOn_Ioi 0 hδ).const_mul C).mul_prod (exp_neg_integrableOn_Ioi 0 hδ)
  rw [Measure.prod_restrict] at hG ⊢
  have hφ : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-r * p.1) • g.free (p.1 - p.2) (f p.2))
      (Ioi 0 ×ˢ Ioi 0) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).smul ?_
    exact g.free_joint.comp_continuousOn ((continuous_fst.sub continuous_snd).continuousOn.prodMk
      (hf.comp continuous_snd.continuousOn
        fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => le_of_lt hp.2))
  have heq : Function.uncurry (g.convolutionKernel r f) = {p : ℝ × ℝ | p.2 < p.1}.indicator
      fun p => Real.exp (-r * p.1) • g.free (p.1 - p.2) (f p.2) := by
    funext p; simp only [Function.uncurry, convolutionKernel, indicator_apply, mem_ofPred_eq]
  refine hG.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    fun p hp => ?_)
  · rw [heq]
    exact (hφ.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  · show ‖g.convolutionKernel r f p.1 p.2‖ ≤ _
    unfold convolutionKernel
    split_ifs with hst
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, g.free_norm]
      calc Real.exp (-r * p.1) * ‖f p.2‖
          ≤ Real.exp (-r * p.1) * (C * Real.exp (ω * p.2)) := by
            gcongr; exact hb _ (le_of_lt hp.2)
        _ = C * Real.exp (-r * p.1 + ω * p.2) := by rw [Real.exp_add]; ring
        _ ≤ C * Real.exp (-δ * p.1 + -δ * p.2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
            show -r * p.1 + ω * p.2 ≤ -((r - ω) / 2) * p.1 + -((r - ω) / 2) * p.2
            nlinarith [mul_nonneg (by linarith : 0 ≤ ω + (r - ω) / 2) (sub_pos.2 hst).le]
        _ = C * Real.exp (-δ * p.1) * Real.exp (-δ * p.2) := by rw [Real.exp_add]; ring
    · rw [norm_zero]; positivity

/-- The Laplace transform of the convolution `∫₀^t F_{t-s} f(s) ds` is the Laplace transform
of the free group applied to the Laplace transform of `f`. -/
lemma integral_exp_smul_convolution {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {C ω : ℝ} (hω : 0 ≤ ω) (hωr : ω < r)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (ω * t)) :
    ∫ t in Ioi 0, Real.exp (-r * t) • ∫ s in 0..t, g.free (t - s) (f s) =
      g.laplace hr (∫ s in Ioi 0, Real.exp (-r * s) • f s) := by
  calc ∫ t in Ioi 0, Real.exp (-r * t) • ∫ s in 0..t, g.free (t - s) (f s)
      = ∫ t in Ioi 0, ∫ s in Ioi 0, g.convolutionKernel r f t s :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht =>
          (g.integral_convolutionKernel_left f ht).symm
    _ = ∫ s in Ioi 0, ∫ t in Ioi 0, g.convolutionKernel r f t s :=
        integral_integral_swap (g.integrable_convolutionKernel hf hω hωr hb)
    _ = ∫ s in Ioi 0, Real.exp (-r * s) • g.laplace hr (f s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs =>
          g.integral_convolutionKernel_right hr f hs
    _ = g.laplace hr (∫ s in Ioi 0, Real.exp (-r * s) • f s) := by
        rw [← (g.laplace hr).integral_comp_comm
          (integrableOn_exp_smul_of_norm_le hf hb hωr)]
        simp only [map_smul]

end IsometricGroup

/-! ## D. The resolvent equation of a bounded perturbation -/

namespace IsometricEvolution

variable [CompleteSpace E] (p : IsometricEvolution E)

lemma norm_orbit_le (a : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.orbit a t‖ ≤ ‖a‖ * Real.exp (‖p.generator‖ * t) :=
  (p.isMildOn_orbit a).norm_le ht

/-- The Laplace transform `∫₀^∞ e^{-r t} u(t) dt` of the mild solution. -/
@[expose] def laplaceOrbit (r : ℝ) (a : E) : E := ∫ t in Ioi 0, Real.exp (-r * t) • p.orbit a t

lemma integrableOn_laplaceOrbit {r : ℝ} (hr : ‖p.generator‖ < r) (a : E) :
    IntegrableOn (fun t => Real.exp (-r * t) • p.orbit a t) (Ioi 0) :=
  integrableOn_exp_smul_of_norm_le (p.isMildOn_orbit a).1 (fun _ ht => p.norm_orbit_le a ht) hr

/-- The Laplace transform of the mild solution solves the resolvent equation
`û = A a + A D û`, where `A` is the Laplace transform of the free group. -/
lemma laplaceOrbit_eq {r : ℝ} (hr : ‖p.generator‖ < r) (a : E) :
    p.laplaceOrbit r a = p.laplace ((norm_nonneg _).trans_lt hr) a +
      p.laplace ((norm_nonneg _).trans_lt hr) (p.generator (p.laplaceOrbit r a)) := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have hD : ∀ t, 0 ≤ t → ‖p.generator (p.orbit a t)‖ ≤
      (‖p.generator‖ * ‖a‖) * Real.exp (‖p.generator‖ * t) := fun t ht =>
    (p.generator.le_opNorm _).trans (by
      rw [mul_assoc]; gcongr; exact p.norm_orbit_le a ht)
  have hconv := p.integral_exp_smul_convolution hr0 (f := fun s => p.generator (p.orbit a s))
    (p.generator.continuous.comp_continuousOn (p.isMildOn_orbit a).1) (norm_nonneg _) hr hD
  have hsplit : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-r * t) • p.orbit a t =
      Real.exp (-r * t) • p.free t a +
        Real.exp (-r * t) • ∫ s in 0..t, p.free (t - s) (p.generator (p.orbit a s)) :=
    fun t ht => by rw [← smul_add, ← (p.isMildOn_orbit a).2 t (le_of_lt ht)]
  have hint : IntegrableOn
      (fun t => Real.exp (-r * t) • ∫ s in 0..t, p.free (t - s) (p.generator (p.orbit a s)))
      (Ioi 0) :=
    ((p.integrableOn_laplaceOrbit hr a).sub (p.integrableOn_laplace hr0 a)).congr_fun
      (fun t ht => by rw [Pi.sub_apply, hsplit t ht, add_sub_cancel_left]) measurableSet_Ioi
  have hI : p.laplaceOrbit r a = p.laplace hr0 a +
      ∫ t in Ioi 0, Real.exp (-r * t) •
        ∫ s in 0..t, p.free (t - s) (p.generator (p.orbit a s)) := by
    unfold laplaceOrbit
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add (p.integrableOn_laplace hr0 a) hint]
    rfl
  conv_lhs => rw [hI]
  rw [hconv, laplaceOrbit, ← p.generator.integral_comp_comm (p.integrableOn_laplaceOrbit hr a)]
  simp only [map_smul]

/-! ## E. The resolvent of a bounded perturbation -/

omit [CompleteSpace E] in
/-- Below the growth bound the resolvent equation has no nonzero homogeneous solution. -/
lemma eq_zero_of_eq_laplace {r : ℝ} (hr : ‖p.generator‖ < r) {w : E}
    (hw : w = p.laplace ((norm_nonneg _).trans_lt hr) (p.generator w)) : w = 0 := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have h1 : ‖w‖ ≤ r⁻¹ * ‖p.generator‖ * ‖w‖ := by
    conv_lhs => rw [hw]
    rw [mul_assoc]
    exact (p.norm_laplace_le hr0 _).trans
      (mul_le_mul_of_nonneg_left (p.generator.le_opNorm w) (inv_nonneg.2 hr0.le))
  have h2 : r⁻¹ * ‖p.generator‖ < 1 := by rw [inv_mul_lt_iff₀ hr0, mul_one]; exact hr
  by_contra h
  have h3 := mul_lt_mul_of_pos_right h2 (norm_pos_iff.2 h)
  linarith

omit [CompleteSpace E] in
/-- Uniqueness of solutions of the resolvent equation `x = A a + A D x`. -/
lemma eq_of_eq_laplace {r : ℝ} (hr : ‖p.generator‖ < r) {a x y : E}
    (hx : x = p.laplace ((norm_nonneg _).trans_lt hr) a +
      p.laplace ((norm_nonneg _).trans_lt hr) (p.generator x))
    (hy : y = p.laplace ((norm_nonneg _).trans_lt hr) a +
      p.laplace ((norm_nonneg _).trans_lt hr) (p.generator y)) : x = y := by
  refine sub_eq_zero.1 (p.eq_zero_of_eq_laplace hr ?_)
  simp only [map_sub]
  conv_lhs => rw [hx, hy]
  abel

lemma laplaceOrbit_add {r : ℝ} (hr : ‖p.generator‖ < r) (x y : E) :
    p.laplaceOrbit r (x + y) = p.laplaceOrbit r x + p.laplaceOrbit r y := by
  refine p.eq_of_eq_laplace hr (p.laplaceOrbit_eq hr _) ?_
  conv_lhs => rw [p.laplaceOrbit_eq hr x, p.laplaceOrbit_eq hr y]
  simp only [map_add]
  abel

lemma laplaceOrbit_smul {r : ℝ} (hr : ‖p.generator‖ < r) (c : ℝ) (x : E) :
    p.laplaceOrbit r (c • x) = c • p.laplaceOrbit r x := by
  refine p.eq_of_eq_laplace hr (p.laplaceOrbit_eq hr _) ?_
  conv_lhs => rw [p.laplaceOrbit_eq hr x]
  simp only [map_smul, smul_add]

lemma norm_laplaceOrbit_le {r : ℝ} (hr : ‖p.generator‖ < r) (a : E) :
    ‖p.laplaceOrbit r a‖ ≤ (r - ‖p.generator‖)⁻¹ * ‖a‖ := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have h1 : ‖p.laplaceOrbit r a‖ ≤
      r⁻¹ * ‖a‖ + r⁻¹ * (‖p.generator‖ * ‖p.laplaceOrbit r a‖) := by
    conv_lhs => rw [p.laplaceOrbit_eq hr a]
    exact (norm_add_le _ _).trans (add_le_add (p.norm_laplace_le hr0 a)
      ((p.norm_laplace_le hr0 _).trans
        (mul_le_mul_of_nonneg_left (p.generator.le_opNorm _) (inv_nonneg.2 hr0.le))))
  set u := p.laplaceOrbit r a
  have h2 : r * ‖u‖ ≤ ‖a‖ + ‖p.generator‖ * ‖u‖ := by
    have := mul_le_mul_of_nonneg_left h1 hr0.le
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul, one_mul] at this
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hr)]
  linarith

/-- The resolvent `a ↦ ∫₀^∞ e^{-r t} u_a(t) dt` of the perturbed generator, as a bounded
operator of norm at most `(r - ‖D‖)⁻¹`. -/
@[expose] def resolvent {r : ℝ} (hr : ‖p.generator‖ < r) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := p.laplaceOrbit r
      map_add' := p.laplaceOrbit_add hr
      map_smul' := p.laplaceOrbit_smul hr }
    (r - ‖p.generator‖)⁻¹ (p.norm_laplaceOrbit_le hr)

lemma resolvent_apply {r : ℝ} (hr : ‖p.generator‖ < r) (a : E) :
    p.resolvent hr a = p.laplaceOrbit r a := rfl

/-- A functional invariant under the free group satisfies
`r φ (R a) = φ a + φ (D (R a))` on the resolvent. -/
lemma rate_mul_map_resolvent (φ : E →L[ℝ] ℝ) (hφ : ∀ t y, φ (p.free t y) = φ y) {r : ℝ}
    (hr : ‖p.generator‖ < r) (a : E) :
    r * φ (p.resolvent hr a) = φ a + φ (p.generator (p.resolvent hr a)) := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  rw [resolvent_apply]
  conv_lhs => rw [p.laplaceOrbit_eq hr a]
  rw [map_add, p.map_laplace φ hφ, p.map_laplace φ hφ, mul_add, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hr0.ne', one_mul, one_mul]

/-- The second resolvent identity `R_q = R_p + R_q J R_p` for two bounded perturbations of the
same isometric group whose generators differ by `J`. -/
lemma resolvent_eq_add {q : IsometricEvolution E}
    (hg : q.toIsometricGroup = p.toIsometricGroup) (J : E →L[ℝ] E)
    (hJ : ∀ x, q.generator x = p.generator x + J x) {r : ℝ} (hp : ‖p.generator‖ < r)
    (hq : ‖q.generator‖ < r) (a : E) :
    q.resolvent hq a = p.resolvent hp a + q.resolvent hq (J (p.resolvent hp a)) := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hp
  have hl : ∀ y, q.laplace ((norm_nonneg _).trans_lt hq) y = p.laplace hr0 y := by
    intro y; rw [IsometricGroup.laplace_apply, IsometricGroup.laplace_apply, hg]
  simp only [resolvent_apply]
  refine q.eq_of_eq_laplace hq (q.laplaceOrbit_eq hq a) ?_
  have hx := p.laplaceOrbit_eq hp a
  have hy := q.laplaceOrbit_eq hq (J (p.laplaceOrbit r a))
  set x := p.laplaceOrbit r a
  set y := q.laplaceOrbit r (J x)
  simp only [hl, hJ] at hy ⊢
  conv_lhs => rw [hx, hy]
  simp only [map_add]
  abel

end IsometricEvolution
