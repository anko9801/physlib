/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.Plancherel
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PhyslibAlpha.Mathematics.Analysis.RieszThorin

/-!
# The dispersive estimate for the free Schrödinger group

The free Schrödinger group `e^{itΔ}` maps `L¹ ∩ L²` into `L^∞` with norm at most
`(4π |t|)^{-n/2}`.

## i. Overview

The free group acts on the Fourier side by the phase `e^{-4π² i t |ξ|²}`. We first damp it to
`e^{-4π² z |ξ|²}` with `Re z > 0`. The damped multiplier is a complex Gaussian, so the damped
group acts by convolution with the inverse Fourier transform of a Gaussian, which is again a
Gaussian with modulus at most `(4π |z|)^{-n/2}`. Hence the damped group maps `L¹ ∩ L²` into
`L^∞` with this bound. Letting `Re z → 0`, the damped group converges strongly in `L²` to the
free group, a subsequence converges almost everywhere, and the bound passes to the limit.

## ii. Key results

- `Dispersive.norm_damped_le` : the bound for the damped group.
- `Dispersive.tendsto_damped` : strong convergence of the damped group to the free group.
- `Dispersive.dispersive_estimate` : `|e^{itΔ} f(x)| ≤ (4π |t|)^{-n/2} ‖f‖₁` almost everywhere.
- `Dispersive.norm_integral_schrodinger_le` : the interpolated `L^{p'} → L^p` estimate in
  bilinear form.

## iii. Table of contents

- A. The free and damped groups
- B. The Gaussian kernel
- C. The damped estimate
- D. The limit
- E. Interpolation with the `L²` isometry

## iv. References

* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Section 2.2.
-/

@[expose] public noncomputable section

namespace Dispersive

open MeasureTheory Filter Set FourierPlancherel
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## A. The free and damped groups -/

/-- The dispersion `4π² |ξ|²` of `-Δ` in the Fourier convention of Mathlib. -/
def dispersion (ξ : E) : ℝ := (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurable_dispersion : Measurable (dispersion (E := E)) := by
  unfold dispersion
  fun_prop

/-- The free Schrödinger group `e^{itΔ}` on `L²`. -/
def schrodinger (t : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  L2.conjPhaseMul (Lp.fourierTransformₗᵢ E ℂ) measurable_dispersion t

/-- The damped multiplier `e^{-z 4π² |ξ|²}`. -/
def damping (z : ℂ) (ξ : E) : ℂ := Complex.exp (-z * dispersion ξ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_damping_le {z : ℂ} (hz : 0 ≤ z.re) (ξ : E) : ‖damping z ξ‖ ≤ 1 := by
  rw [damping, Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have hd : 0 ≤ dispersion ξ := by unfold dispersion; positivity
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurable_damping (z : ℂ) : Measurable (damping (E := E) z) := by
  unfold damping
  exact Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp measurable_dispersion))

lemma memLp_damping {z : ℂ} (hz : 0 ≤ z.re) : MemLp (damping (E := E) z) ⊤ volume :=
  memLp_top_of_bound (measurable_damping z).aestronglyMeasurable 1
    (ae_of_all _ (norm_damping_le hz))

/-- The damped Schrödinger group `e^{zΔ}` with `Re z ≥ 0`. -/
def damped {z : ℂ} (hz : 0 ≤ z.re) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    L2.scalarMultiplier (memLp_damping hz) ∘L
      (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-! ## B. The Gaussian kernel -/

lemma re_mul_z (z : ℂ) : ((2 * Real.pi : ℂ) ^ 2 * z).re = (2 * Real.pi) ^ 2 * z.re := by
  rw [show ((2 * Real.pi : ℂ)) ^ 2 = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian `damping z` as a Gaussian in `‖ξ‖²`. -/
lemma damping_eq (z : ℂ) (ξ : E) :
    damping z ξ = Complex.exp (-((2 * Real.pi) ^ 2 * z) * ‖ξ‖ ^ 2) := by
  rw [damping, dispersion]
  congr 1
  push_cast
  ring

lemma integrable_damping {z : ℂ} (hz : 0 < z.re) : Integrable (damping (E := E) z) := by
  have hb : 0 < ((2 * Real.pi) ^ 2 * z).re := by
    rw [re_mul_z]
    positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0
  simp only [zero_mul, add_zero] at h
  exact h.congr (ae_of_all _ fun ξ => (damping_eq z ξ).symm)

/-- The modulus of the inverse Fourier transform of the damped multiplier is at most
`(4π |z|)^{-n/2}`. -/
lemma norm_fourierInv_damping_le {z : ℂ} (hz : 0 < z.re) (v : E) :
    ‖𝓕⁻ (damping (E := E) z) v‖ ≤ (4 * Real.pi * ‖z‖) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  set b : ℂ := (2 * Real.pi) ^ 2 * z
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hb0 : b ≠ 0 := mul_ne_zero (by norm_num [Real.pi_ne_zero]) hz0
  have hb : 0 < b.re := by
    rw [show b.re = (2 * Real.pi) ^ 2 * z.re from re_mul_z z]
    positivity
  rw [Real.fourierInv_eq_fourier_neg]
  have hf : (damping (E := E) z) = fun v => Complex.exp (-b * ‖v‖ ^ 2) :=
    funext fun ξ => damping_eq z ξ
  have hexpo : ((Module.finrank ℝ E : ℂ) / 2) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hf, fourier_gaussian_innerProductSpace hb, norm_mul, hexpo, Complex.norm_cpow_real]
  have hexp : ‖Complex.exp (-Real.pi ^ 2 * ‖-v‖ ^ 2 / b)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ (b⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg hb.le (Complex.normSq_nonneg _)
    rw [div_eq_mul_inv, Complex.mul_re]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.neg_im, Complex.mul_im]
    norm_cast
    simp only [mul_zero, sub_zero, zero_mul, add_zero]
    nlinarith [sq_nonneg (Real.pi * ‖-v‖)]
  have hnorm : ‖(Real.pi : ℂ) / b‖ = (4 * Real.pi * ‖z‖)⁻¹ := by
    have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul,
      norm_pow, h2]
    field_simp
    ring
  calc ‖(Real.pi : ℂ) / b‖ ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ‖Complex.exp (-Real.pi ^ 2 * ‖-v‖ ^ 2 / b)‖
      ≤ ‖(Real.pi : ℂ) / b‖ ^ ((Module.finrank ℝ E : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by
        rw [mul_one, hnorm, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          neg_div]

/-! ## C. The damped estimate -/

variable {z : ℂ} {f : E → ℂ}

private lemma integrable_fourier_mul (hz : 0 < z.re) (h1 : Integrable f) :
    Integrable fun ξ => damping z ξ * 𝓕 f ξ := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  refine ((integrable_damping hz).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun ξ => Real.norm_fourier_le_integral_norm f ξ)).congr
    (ae_of_all _ fun ξ => mul_comm _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exp_inner_mul (x y ξ : E) :
    Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) *
      Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I) =
      Complex.exp (↑(2 * Real.pi * ⟪ξ, x - y⟫) * Complex.I) := by
  rw [← Complex.exp_add, inner_sub_right, real_inner_comm y ξ]
  congr 1
  push_cast
  ring

/-- The damped group acts on `L¹` data by convolution with `𝓕⁻ (damping z)`. -/
private lemma fourierInv_damping_eq (hz : 0 < z.re) (h1 : Integrable f) (x : E) :
    𝓕⁻ (fun ξ => damping z ξ * 𝓕 f ξ) x = ∫ y, f y * 𝓕⁻ (damping (E := E) z) (x - y) := by
  have hint : Integrable (fun p : E × E => Complex.exp (↑(2 * Real.pi * ⟪p.1, x⟫) * Complex.I) *
      (damping z p.1 * (Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I) * f p.2)))
      (volume.prod volume) := by
    refine ((integrable_damping hz).norm.mul_prod h1.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (((measurable_damping z).comp measurable_fst).aestronglyMeasurable.mul
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (h1.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))))
    · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl
  simp only [Real.fourierInv_eq', Real.fourier_eq', smul_eq_mul]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [← exp_inner_mul x y ξ]
  ring

/-- **The damped estimate.** For `Re z > 0` and `f ∈ L¹ ∩ L²`,
`|e^{zΔ} f(x)| ≤ (4π |z|)^{-n/2} ‖f‖₁` almost everywhere. -/
lemma norm_damped_le (hz : 0 < z.re) (h1 : Integrable f) (h2 : MemLp f 2) :
    ∀ᵐ x ∂volume, ‖damped hz.le (h2.toLp f) x‖ ≤
      (4 * Real.pi * ‖z‖) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ y, ‖f y‖ := by
  set C := (4 * Real.pi * ‖z‖) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hF : ⇑(𝓕 (damped hz.le (h2.toLp f)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ => damping z ξ * 𝓕 f ξ := by
    change ⇑((Lp.fourierTransformₗᵢ E ℂ) ((Lp.fourierTransformₗᵢ E ℂ).symm
      (L2.scalarMultiplier (memLp_damping hz.le)
        ((Lp.fourierTransformₗᵢ E ℂ) (h2.toLp f))))) =ᵐ[_] _
    rw [LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [L2.scalarMultiplier_apply_ae (memLp_damping hz.le)
      ((Lp.fourierTransformₗᵢ E ℂ) (h2.toLp f)), forward_rep h1 h2] with ξ h₁ h₂
    rw [h₁, smul_eq_mul]
    exact congrArg _ h₂
  filter_upwards [inverse_rep (integrable_fourier_mul hz h1) hF] with x hx
  rw [hx, fourierInv_damping_eq hz h1 x]
  refine (norm_integral_le_of_norm_le (h1.norm.const_mul C) (ae_of_all _ fun y => ?_)).trans
    (by rw [integral_const_mul])
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fourierInv_damping_le hz (x - y)) (norm_nonneg _)

/-! ## D. The limit -/

/-- The damping parameter `max ε 0 + i t`. -/
def param (ε t : ℝ) : ℂ := ((max ε 0 : ℝ) : ℂ) + t * Complex.I

lemma param_re (ε t : ℝ) : 0 ≤ (param ε t).re := by
  simp [param]

/-- The damped group `e^{(ε + it)Δ}`, defined for every real `ε` through `max ε 0`. -/
def heat (ε t : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  damped (param_re ε t)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma damping_param_tendsto (t : ℝ) (ξ : E) :
    Tendsto (fun ε => damping (param ε t) ξ) (𝓝 0)
      (𝓝 (Complex.exp (-Complex.I * (t * dispersion ξ)))) := by
  have hc : Continuous fun ε : ℝ => damping (param ε t) ξ := by
    unfold damping param
    fun_prop
  have h := hc.tendsto 0
  convert h using 2
  simp only [damping, param, max_self, Complex.ofReal_zero, zero_add]
  ring_nf

/-- **The damped group converges strongly to the free group as `ε → 0`.** -/
lemma tendsto_heat (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    Tendsto (fun ε => heat ε t g) (𝓝 0) (𝓝 (schrodinger t g)) := by
  set e := Lp.fourierTransformₗᵢ E ℂ
  set G := e g
  have hdist (ε : ℝ) : dist (heat ε t g) (schrodinger t g) =
      ‖L2.scalarMultiplier (memLp_damping (param_re ε t)) G -
        L2.phaseMul volume measurable_dispersion t G‖ := by
    rw [dist_eq_norm]
    change ‖e.symm (L2.scalarMultiplier (memLp_damping (param_re ε t)) G) -
      e.symm (L2.phaseMul volume measurable_dispersion t G)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [hdist]
  let f := fun (ε : ℝ) (ξ : E) =>
    ‖(damping (param ε t) ξ - Complex.exp (-Complex.I * (t * dispersion ξ))) * G ξ‖ ^ 2
  have he (ε : ℝ) : ‖L2.scalarMultiplier (memLp_damping (param_re ε t)) G -
      L2.phaseMul volume measurable_dispersion t G‖ ^ 2 = ∫ ξ, f ε ξ := by
    rw [L2.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (L2.scalarMultiplier (memLp_damping (param_re ε t)) G)
        (L2.phaseMul volume measurable_dispersion t G),
      L2.scalarMultiplier_apply_ae (memLp_damping (param_re ε t)) G,
      L2.phaseMul_apply_ae (μ := volume) measurable_dispersion t G] with ξ h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, smul_eq_mul, smul_eq_mul, ← sub_mul]
  have hD : Tendsto (fun ε => ∫ ξ, f ε ξ) (𝓝 0) (𝓝 0) := by
    suffices hT : Tendsto (fun ε => ∫ ξ, f ε ξ) (𝓝 0) (𝓝 (∫ _ : E, (0 : ℝ))) by simpa using hT
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖G ξ‖ ^ 2) ?_ ?_ ?_ ?_
    · refine .of_forall fun ε => ?_
      have hm : Measurable fun ξ : E => damping (param ε t) ξ -
          Complex.exp (-Complex.I * (t * dispersion ξ)) :=
        (measurable_damping _).sub (Complex.measurable_exp.comp (measurable_const.mul
          (measurable_const.mul (Complex.measurable_ofReal.comp measurable_dispersion))))
      exact (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G)).norm.pow 2
    · refine .of_forall fun ε => ae_of_all _ fun ξ => ?_
      have h1 := norm_damping_le (param_re ε t) ξ
      have h2 : ‖Complex.exp (-Complex.I * (t * dispersion ξ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      have h3 := norm_sub_le (damping (param ε t) ξ) (Complex.exp (-Complex.I * (t * dispersion ξ)))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [f]
      rw [norm_mul, mul_pow]
      have : ‖damping (param ε t) ξ - Complex.exp (-Complex.I * (t * dispersion ξ))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg
          (damping (param ε t) ξ - Complex.exp (-Complex.I * (t * dispersion ξ)))]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · have h : Integrable (fun ξ => ‖G ξ‖ ^ 2) :=
        (show MemLp (G : E → ℂ) (2 : ℕ) volume by simpa using Lp.memLp G).integrable_norm_pow
          (by decide)
      exact h.const_mul 4
    · refine ae_of_all _ fun ξ => ?_
      have h := ((damping_param_tendsto t ξ).sub_const
        (Complex.exp (-Complex.I * (t * dispersion ξ)))).mul_const (G ξ)
      rw [sub_self, zero_mul] at h
      simpa [f] using ((continuous_norm.tendsto 0).comp h).pow 2
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hS

/-- **The dispersive estimate.** For `t ≠ 0` and `f ∈ L¹ ∩ L²`,
`|e^{itΔ} f(x)| ≤ (4π |t|)^{-n/2} ‖f‖₁` for almost every `x`. -/
theorem dispersive_estimate {t : ℝ} (ht : t ≠ 0) (h1 : Integrable f) (h2 : MemLp f 2) :
    ∀ᵐ x ∂volume, ‖schrodinger t (h2.toLp f) x‖ ≤
      (4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ y, ‖f y‖ := by
  set C := (4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ y, ‖f y‖
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos (k : ℕ) : 0 < ε k := by positivity
  -- convergence in `L²`, hence in measure
  have hL : Tendsto (fun k => heat (ε k) t (h2.toLp f)) atTop (𝓝 (schrodinger t (h2.toLp f))) :=
    (tendsto_heat t (h2.toLp f)).comp hε
  have hM : TendstoInMeasure volume (fun k => ⇑(heat (ε k) t (h2.toLp f))) atTop
      ⇑(schrodinger t (h2.toLp f)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hL)
    have heq (k : ℕ) : eLpNorm (⇑(heat (ε k) t (h2.toLp f)) - ⇑(schrodinger t (h2.toLp f))) 2
        volume = ENNReal.ofReal ‖heat (ε k) t (h2.toLp f) - schrodinger t (h2.toLp f)‖ := by
      rw [← eLpNorm_congr_ae (Lp.coeFn_sub _ _), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp only [heq]
    have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
    rw [ENNReal.ofReal_zero] at h'
    exact h'
  obtain ⟨ns, -, hns⟩ := hM.exists_seq_tendsto_ae
  -- the uniform bound along the sequence
  have hbound : ∀ᵐ x ∂volume, ∀ k, ‖heat (ε k) t (h2.toLp f) x‖ ≤ C := by
    rw [ae_all_iff]
    intro k
    have hz : 0 < (param (ε k) t).re := by simp [param, (hεpos k).le, hεpos k]
    filter_upwards [norm_damped_le hz h1 h2] with x hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
    have ht' : 0 < 4 * Real.pi * |t| := by positivity
    refine Real.rpow_le_rpow_of_nonpos ht' ?_ (by
      have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
      linarith)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |t| = |(param (ε k) t).im| := by simp [param]
      _ ≤ ‖param (ε k) t‖ := Complex.abs_im_le_norm _
  filter_upwards [hns, hbound] with x hx hb
  exact le_of_tendsto ((continuous_norm.tendsto _).comp hx)
    (Eventually.of_forall fun i => hb (ns i))

/-! ## E. Interpolation with the `L²` isometry -/

lemma norm_schrodinger (t : ℝ) (u : Lp ℂ 2 (volume : Measure E)) : ‖schrodinger t u‖ = ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ E ℂ).symm (L2.phaseMul volume measurable_dispersion t
    ((Lp.fourierTransformₗᵢ E ℂ) u))‖ = _
  rw [LinearIsometryEquiv.norm_map, L2.norm_phaseMul_apply, LinearIsometryEquiv.norm_map]

/-- **The `L^{p'} → L^p` estimate**, by Riesz–Thorin between the dispersive estimate and the
`L²` isometry: for `1 < q < 2` and simple `φ, g` with `∫ |φ|^q = ∫ |g|^q = 1`,
`|∫ e^{itΔ} φ · g| ≤ ((4π |t|)^{-n/2})^{1-θ}` with `θ = 2 - 2/q`. -/
theorem norm_integral_schrodinger_le {t : ℝ} (ht : t ≠ 0) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {φ g : SimpleFunc E ℂ} (hφ : Integrable φ) (hg : Integrable g) (hφ2 : MemLp φ 2)
    (hφ1 : ∫ x, ‖φ x‖ ^ q = 1) (hg1 : ∫ x, ‖g x‖ ^ q = 1) :
    ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖ ≤
      ((4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ (1 - (2 - 2 / q)) := by
  have h := RieszThorin.norm_integral_le (T := schrodinger t)
    (A₀ := (4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (A₁ := 1)
    (fun u hu => by
      have h := dispersive_estimate ht hu (Lp.memLp u)
      rwa [Lp.toLp_coeFn] at h)
    (fun u => by rw [norm_schrodinger, one_mul]) hq1 hq2 hφ hg hφ2 hφ1 hg1
  simpa using h

end Dispersive
