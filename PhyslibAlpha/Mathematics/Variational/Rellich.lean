/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhyslibAlpha.Mathematics.Variational.WeakGradient

/-!
# Local Rellich compactness

A sequence in `H¹(E)` of functions supported in a fixed ball, with uniformly bounded `L²`
norms and gradient `L²` norms, has a subsequence converging in `L²`.

## i. Overview

The proof goes through the Fourier transform. For `u` supported in the ball of radius `R`,
the Fourier integral `û` is bounded by `‖u‖₁` and Lipschitz with constant `2πR ‖u‖₁`, and
`‖u‖₁` is controlled by `‖u‖₂` because the ball has finite volume. A diagonal argument over a
dense sequence of frequencies then gives a subsequence along which `û` converges uniformly on
compact sets. Testing the weak gradient against plane waves gives `ĝ_v = 2πi ⟪v, ξ⟫ û`, so
the weighted Plancherel identity `∫ ‖ξ‖² |û|² = (2π)⁻² ‖∇u‖₂²` bounds the high frequencies
uniformly. Plancherel's theorem turns the two estimates into the Cauchy property in `L²`.

Mathlib's Plancherel theorem concerns the `L²` Fourier transform, defined by extension from
Schwartz functions. Section A identifies it with the Fourier integral on `L¹ ∩ L²` by testing
against smooth compactly supported functions through tempered distributions.

## ii. Key results

- `coeFn_fourier_toLp` : the `L²` Fourier transform of an `L¹ ∩ L²` function is its Fourier
  integral.
- `integral_norm_sq_fourier` : Plancherel's theorem on `L¹ ∩ L²`.
- `HasWeakGrad.fourier_inner` : `ĝ_v = 2πi ⟪v, ξ⟫ û` for compactly supported `u`.
- `HasWeakGrad.integral_norm_sq_mul_fourier` : the weighted Plancherel identity.
- `exists_subseq_tendsto_of_hasWeakGrad` : local Rellich compactness.

## iii. Table of contents

- A. Plancherel for integrable square-integrable functions
- B. Fourier transform of weak gradients
- C. Bounds for Fourier transforms of compactly supported functions
- D. Diagonal subsequences of equi-Lipschitz families
- E. Local Rellich compactness

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorem 8.6.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §5.7.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff RealInnerProductSpace

/-! ## A. Plancherel for integrable square-integrable functions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For an integrable square-integrable `f`, the `L²` Fourier transform of `f` is represented
by the pointwise Fourier integral of `f`. -/
theorem coeFn_fourier_toLp {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E))).locallyIntegrable (by norm_num))
    hc.locallyIntegrable fun g hg hgc => ?_
  set G : 𝓢(E, ℂ) := (hgc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  have lhs : ∫ x, g x • ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
      Lp.toTemperedDistribution (𝓕 (h2.toLp f)) G := by
    rw [Lp.toTemperedDistribution_apply]; rfl
  rw [lhs, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (𝓕 G) x • (h2.toLp f : E → ℂ) x = ∫ x, (𝓕 G) x • f x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e1]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ E) Real.continuous_fourierChar
    (innerSL ℝ (E := E)).continuous₂ h1 G.integrable
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y; simp
  rw [hflip] at this
  calc ∫ x, (𝓕 G) x • f x = ∫ x, f x • (𝓕 (G : E → ℂ)) x := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm]; rfl
    _ = ∫ ξ, (𝓕 f) ξ • G ξ := this.symm
    _ = ∫ ξ, g ξ • 𝓕 f ξ := by
        congr 1; funext ξ; rw [hG, Complex.real_smul, smul_eq_mul, mul_comm]

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
lemma Lp.norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : E → ℂ) x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
  have : ∀ x, inner ℂ ((f : E → ℂ) x) ((f : E → ℂ) x) = ((‖(f : E → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    fun x => by simp [inner_self_eq_norm_sq_to_K]
  simp_rw [this]
  rw [integral_complex_ofReal]
  rfl

lemma integral_norm_sq_eq_norm_toLp {f : E → ℂ} (h2 : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = ‖h2.toLp f‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral]
  exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])

/-- Plancherel's theorem for integrable square-integrable functions, with the pointwise
Fourier integral. -/
theorem integral_norm_sq_fourier {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_norm_toLp h2, ← Lp.norm_fourier_eq, Lp.norm_sq_eq_integral]
  exact integral_congr_ae ((coeFn_fourier_toLp h1 h2).mono fun x hx => by simp only [hx])

/-! ## B. Fourier transform of weak gradients -/

variable {u : E → ℝ} {g : E → E}

/-- The defining identity of a weak gradient for complex-valued test functions. -/
lemma HasWeakGrad.integral_eq_complex (h : HasWeakGrad u g) {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : E) :
    ∫ x, (u x : ℂ) * fderiv ℝ φ x v = -∫ x, (⟪g x, v⟫ : ℂ) * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hre : ContDiff ℝ ∞ (fun x => (φ x).re) := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ ∞ (fun x => (φ x).im) := Complex.imCLM.contDiff.comp hφ
  have hrec : HasCompactSupport (fun x => (φ x).re) := hφc.comp_left Complex.zero_re
  have himc : HasCompactSupport (fun x => (φ x).im) := hφc.comp_left Complex.zero_im
  have dre : ∀ x, fderiv ℝ (fun x => (φ x).re) x v = (fderiv ℝ φ x v).re := fun x => by
    rw [show (fun x => (φ x).re) = Complex.reCLM ∘ φ from rfl,
      fderiv_comp x Complex.reCLM.differentiableAt (hφ1.differentiable one_ne_zero x)]
    simp
  have dim : ∀ x, fderiv ℝ (fun x => (φ x).im) x v = (fderiv ℝ φ x v).im := fun x => by
    rw [show (fun x => (φ x).im) = Complex.imCLM ∘ φ from rfl,
      fderiv_comp x Complex.imCLM.differentiableAt (hφ1.differentiable one_ne_zero x)]
    simp
  have er := h.integral_eq _ hre hrec v
  have ei := h.integral_eq _ him himc v
  simp only [dre, dim] at er ei
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x v :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℂ => L v) (by simp)
  have i1 := integrable_mul_of_memLp_two h.memLp (Complex.continuous_re.comp hdφ)
    (hdφc.comp_left Complex.zero_re)
  have i2 := integrable_mul_of_memLp_two h.memLp (Complex.continuous_im.comp hdφ)
    (hdφc.comp_left Complex.zero_im)
  have i3 := integrable_mul_of_memLp_two (h.memLp_grad.inner_const v)
    (Complex.continuous_re.comp hφ.continuous) hrec
  have i4 := integrable_mul_of_memLp_two (h.memLp_grad.inner_const v)
    (Complex.continuous_im.comp hφ.continuous) himc
  have l : ∫ x, (u x : ℂ) * fderiv ℝ φ x v =
      ((∫ x, u x * (fderiv ℝ φ x v).re : ℝ) : ℂ) + ((∫ x, u x * (fderiv ℝ φ x v).im : ℝ) : ℂ)
        * Complex.I := by
    rw [integral_complex_ofReal.symm, integral_complex_ofReal.symm, ← integral_mul_const,
      ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
    congr 1; funext x
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ φ x v)]
    push_cast; ring
  have r : ∫ x, (⟪g x, v⟫ : ℂ) * φ x =
      ((∫ x, ⟪g x, v⟫ * (φ x).re : ℝ) : ℂ) + ((∫ x, ⟪g x, v⟫ * (φ x).im : ℝ) : ℂ)
        * Complex.I := by
    rw [integral_complex_ofReal.symm, integral_complex_ofReal.symm, ← integral_mul_const,
      ← integral_add i3.ofReal (i4.ofReal.mul_const _)]
    congr 1; funext x
    conv_lhs => rw [← Complex.re_add_im (φ x)]
    push_cast; ring
  rw [l, r, er, ei]
  push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The plane wave `x ↦ 𝐞 (-⟪x, ξ⟫)` is smooth. -/
lemma contDiff_fourierChar_inner (ξ : E) : ContDiff ℝ ∞ fun x : E => (𝐞 (-⟪x, ξ⟫) : ℂ) := by
  simp only [Real.fourierChar_apply]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const).neg)).mul contDiff_const)

/-- For a function supported in the ball of radius `R`, the Fourier transform of a
component of its weak gradient is `2πi ⟪v, ξ⟫` times its Fourier transform. -/
theorem HasWeakGrad.fourier_inner (h : HasWeakGrad u g) {R : ℝ}
    (hu : ∀ x, R < ‖x‖ → u x = 0) (hg : ∀ x, R < ‖x‖ → g x = 0) (v ξ : E) :
    𝓕 (fun x => (⟪g x, v⟫ : ℂ)) ξ =
      2 * Real.pi * Complex.I * ⟪v, ξ⟫ * 𝓕 (fun x => (u x : ℂ)) ξ := by
  let ψ : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set e : E → ℂ := fun x => (𝐞 (-⟪x, ξ⟫) : ℂ) with he
  have hψ1 : ∀ x, ‖x‖ ≤ R → (fun y => ((ψ y : ℝ) : ℂ)) =ᶠ[nhds x] fun _ => 1 := fun x hx => by
    have : x ∈ Metric.ball (0 : E) ψ.rIn := by
      rw [mem_ball_zero_iff]; show ‖x‖ < |R| + 1; linarith [le_abs_self R]
    filter_upwards [ψ.eventuallyEq_one_of_mem_ball this] with y hy
    simp [hy]
  have hφ : ContDiff ℝ ∞ (fun x => ((ψ x : ℝ) : ℂ) * e x) :=
    (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul (contDiff_fourierChar_inner ξ)
  have hφc : HasCompactSupport (fun x => ((ψ x : ℝ) : ℂ) * e x) :=
    (ψ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_right
  have key := h.integral_eq_complex hφ hφc v
  have hde : ∀ x, fderiv ℝ e x v = -2 * Real.pi * Complex.I * ⟪v, ξ⟫ * e x := fun x => by
    have := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ (E := E)) x v ξ
    rw [he]; refine this.trans ?_; rw [innerSL_apply_apply, innerSL_apply_apply]
  have lhs : ∫ x, (u x : ℂ) * fderiv ℝ (fun x => ((ψ x : ℝ) : ℂ) * e x) x v =
      -2 * Real.pi * Complex.I * ⟪v, ξ⟫ * 𝓕 (fun x => (u x : ℂ)) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; funext x
    by_cases hx : ‖x‖ ≤ R
    · have hev : (fun x => ((ψ x : ℝ) : ℂ) * e x) =ᶠ[nhds x] e := by
        filter_upwards [hψ1 x hx] with y hy
        rw [hy, one_mul]
      rw [hev.fderiv_eq, hde, Circle.smul_def, smul_eq_mul]
      ring
    · rw [hu x (not_le.1 hx)]; simp
  have rhs : ∫ x, (⟪g x, v⟫ : ℂ) * (((ψ x : ℝ) : ℂ) * e x) =
      𝓕 (fun x => (⟪g x, v⟫ : ℂ)) ξ := by
    rw [Real.fourier_eq]
    congr 1; funext x
    by_cases hx : ‖x‖ ≤ R
    · have := (hψ1 x hx).eq_of_nhds
      rw [this, one_mul, Circle.smul_def, smul_eq_mul, mul_comm]
    · rw [hg x (not_le.1 hx)]; simp
  rw [lhs, rhs] at key
  linear_combination key

/-! ## C. Bounds for Fourier transforms of compactly supported functions -/

section Bounds

variable {F : Type*} [NormedAddCommGroup F]

/-- A square-integrable function vanishing outside a ball is integrable. -/
lemma integrable_of_memLp_two_of_vanishing {f : E → F} (hf : MemLp f 2) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) : Integrable f := by
  have : Fact (volume (Metric.closedBall (0 : E) R) < ⊤) := ⟨measure_closedBall_lt_top⟩
  have hon : IntegrableOn f (Metric.closedBall (0 : E) R) :=
    (hf.restrict _).integrable (by norm_num)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hon
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h; exact hx (hR x (not_le.1 h))

/-- The `L¹` norm of a function vanishing outside a ball is bounded by its squared `L²`
norm plus the volume of the ball. -/
lemma integral_norm_le_of_vanishing {f : E → F} (hf : MemLp f 2) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    ∫ x, ‖f x‖ ≤ (∫ x, ‖f x‖ ^ 2) + volume.real (Metric.closedBall (0 : E) R) := by
  have i1 := (integrable_of_memLp_two_of_vanishing hf hR).norm
  have i2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have i3 : Integrable ((Metric.closedBall (0 : E) R).indicator (1 : E → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  rw [← integral_indicator_one measurableSet_closedBall, ← integral_add i2 i3]
  refine integral_mono i1 (i2.add i3) fun x => ?_
  by_cases hx : ‖x‖ ≤ R
  · have : x ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    simp only [Set.indicator_of_mem this, Pi.one_apply]
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rw [hR x (not_le.1 hx), norm_zero]
    exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

end Bounds

/-- The character `𝐞` is Lipschitz with constant `2π`. -/
lemma norm_fourierChar_sub_le (a b : ℝ) : ‖(𝐞 a : ℂ) - 𝐞 b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : (𝐞 a : ℂ) = 𝐞 (a - b) * 𝐞 b := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [h, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, Real.fourierChar_apply,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- The Fourier transform of an integrable function vanishing outside the ball of radius `R`
is Lipschitz with constant `2πR ∫ ‖f‖`. -/
lemma norm_fourier_sub_le {f : E → ℂ} (hf : Integrable f) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) (ξ η : E) :
    ‖𝓕 f ξ - 𝓕 f η‖ ≤ 2 * Real.pi * R * ‖ξ - η‖ * ∫ x, ‖f x‖ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff η).2 hf),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hf.norm.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_))
  simp only [Circle.smul_def, smul_eq_mul, ← sub_mul, norm_mul]
  by_cases hx : ‖x‖ ≤ R
  · gcongr
    refine (norm_fourierChar_sub_le _ _).trans ?_
    have : |-⟪x, ξ⟫ - -⟪x, η⟫| ≤ R * ‖ξ - η‖ := by
      rw [show -⟪x, ξ⟫ - -⟪x, η⟫ = ⟪x, η - ξ⟫ by rw [inner_sub_right]; ring, norm_sub_rev]
      exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · rw [hR x (not_le.1 hx)]; simp

/-- An integrable square-integrable function has square-integrable Fourier transform. -/
lemma integrable_norm_sq_fourier {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    Integrable fun ξ => ‖𝓕 f ξ‖ ^ 2 := by
  have hL := Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E))
  refine ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL).congr ?_
  exact (coeFn_fourier_toLp h1 h2).mono fun x hx => by simp only [hx]

/-- The weighted Plancherel identity: for `u ∈ H¹` vanishing outside a ball, together with
its weak gradient, `∫ ‖ξ‖² |û|² = (2π)⁻² ∫ ‖∇u‖²`. -/
theorem HasWeakGrad.integral_norm_sq_mul_fourier (h : HasWeakGrad u g) {R : ℝ}
    (hu : ∀ x, R < ‖x‖ → u x = 0) (hg : ∀ x, R < ‖x‖ → g x = 0) :
    Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2) ∧
    ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 =
      (∫ x, ‖g x‖ ^ 2) / (2 * Real.pi) ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  set G : _ → E → ℂ := fun i x => ((⟪g x, b i⟫ : ℝ) : ℂ)
  have hG2 : ∀ i, MemLp (G i) 2 := fun i => (h.memLp_grad.inner_const (b i)).ofReal
  have hG1 : ∀ i, Integrable (G i) := fun i =>
    integrable_of_memLp_two_of_vanishing (R := R) (hG2 i) fun x hx => by simp [G, hg x hx]
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hpt : ∀ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 =
      (∑ i, ‖𝓕 (G i) ξ‖ ^ 2) / (2 * Real.pi) ^ 2 := fun ξ => by
    have : ∀ i, ‖𝓕 (G i) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (⟪ξ, b i⟫ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2) := fun i => by
      rw [show G i = fun x => ((⟪g x, b i⟫ : ℝ) : ℂ) from rfl, h.fourier_inner hu hg]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, real_inner_comm (b i) ξ, mul_one]
      rw [mul_pow, mul_pow, sq_abs]; ring
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_inner_left]
    field_simp
  have hint : Integrable fun ξ => (∑ i, ‖𝓕 (G i) ξ‖ ^ 2) / (2 * Real.pi) ^ 2 :=
    (integrable_finsetSum _ fun i _ => integrable_norm_sq_fourier (hG1 i) (hG2 i)).div_const _
  refine ⟨hint.congr (Filter.Eventually.of_forall fun ξ => (hpt ξ).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_div, integral_finsetSum _ fun i _ => integrable_norm_sq_fourier (hG1 i) (hG2 i)]
  congr 1
  simp_rw [fun i => integral_norm_sq_fourier (hG1 i) (hG2 i)]
  rw [← integral_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hG2 i).aestronglyMeasurable).1 (hG2 i)]
  congr 1; funext x
  simp only [G, Complex.norm_real, Real.norm_eq_abs, sq_abs, b.sum_sq_inner_left]

/-! ## D. Diagonal subsequences of equi-Lipschitz families -/

section Diagonal

open Filter Topology

/-- A uniformly bounded sequence of functions has a subsequence that converges at every point
of a given sequence of points. -/
lemma exists_subseq_cauchySeq_comp {X : Type*} {F : ℕ → X → ℂ} {A : ℝ}
    (hA : ∀ k ξ, ‖F k ξ‖ ≤ A) (d : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, CauchySeq fun k => F (φ k) (d j) := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : ℂ) A) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k j => F k (d j))
    fun k j _ => by simpa using hA k (d j)
  exact ⟨φ, hφ, fun j => (tendsto_pi_nhds.1 hlim j).cauchySeq⟩

/-- An equi-Lipschitz sequence of functions that is Cauchy on a dense sequence of points is
uniformly Cauchy on every compact set. -/
lemma exists_forall_norm_sub_lt {X : Type*} [PseudoMetricSpace X] {F : ℕ → X → ℂ} {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ k ξ η, ‖F k ξ - F k η‖ ≤ Λ * dist ξ η) {d : ℕ → X}
    (hd : DenseRange d) (hc : ∀ j, CauchySeq fun k => F k (d j)) {K : Set X}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ ξ ∈ K, ‖F m ξ - F n ξ‖ < δ := by
  set r := δ / (3 * Λ + 1)
  have hr : 0 < r := by positivity
  have hΛr : Λ * r ≤ δ / 3 := by
    rw [show r = δ / (3 * Λ + 1) from rfl, mul_div_assoc', div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun j => Metric.ball (d j) r)
    (fun _ => Metric.isOpen_ball) fun ξ _ => by
      obtain ⟨j, hj⟩ := hd.exists_dist_lt ξ hr
      exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hev : ∀ j, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖F m (d j) - F n (d j)‖ < δ / 3 := fun j => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hc j) (δ / 3) (by positivity)
    exact ⟨N, fun m hm n hn => by rw [← dist_eq_norm]; exact hN m hm n hn⟩
  choose N hN using hev
  refine ⟨S.sup N, fun m hm n hn ξ hξ => ?_⟩
  obtain ⟨j, hjS, hj⟩ := Set.mem_iUnion₂.1 (hS hξ)
  have hNj : N j ≤ S.sup N := Finset.le_sup hjS
  have h1 := hΛ m ξ (d j)
  have h2 := hΛ n (d j) ξ
  have h3 := hN j m (hNj.trans hm) n (hNj.trans hn)
  have hdist : dist ξ (d j) < r := hj
  have hdist' : Λ * dist ξ (d j) ≤ Λ * r := mul_le_mul_of_nonneg_left hdist.le hΛ0
  rw [dist_comm] at h2
  calc ‖F m ξ - F n ξ‖
      ≤ ‖F m ξ - F m (d j)‖ + ‖F m (d j) - F n (d j)‖ + ‖F n (d j) - F n ξ‖ := by
        have := norm_add₃_le (a := F m ξ - F m (d j)) (b := F m (d j) - F n (d j))
          (c := F n (d j) - F n ξ)
        simpa using this
    _ < Λ * r + δ / 3 + Λ * r := by linarith
    _ ≤ δ := by linarith

end Diagonal

/-! ## E. Local Rellich compactness -/

/-- The Fourier transform of a difference of integrable functions. -/
lemma fourier_sub_apply {f₁ f₂ : E → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (ξ : E) :
    𝓕 (fun x => f₁ x - f₂ x) ξ = 𝓕 f₁ ξ - 𝓕 f₂ ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).2 h₁) ((Real.fourierIntegral_convergent_iff ξ).2 h₂)]
  simp_rw [smul_sub]

/-- The squared `L²` norm of a real function is the integral of its square. -/
lemma Lp.norm_sq_eq_integral_real (f : Lp ℝ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x, (f : E → ℝ) x ^ 2 := by
  rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
  simp

/-- The splitting estimate behind Rellich's theorem: two functions that are `δ`-close on the
ball of radius `ρ` and whose weighted squared norms `∫ ‖ξ‖² |F|²` are at most `W` are close
in `L²`. -/
lemma integral_norm_sq_sub_le {Fa Fb : E → ℂ} {ρ δ W : ℝ} (hρ : 0 < ρ)
    (hin : ∀ ξ, ‖ξ‖ ≤ ρ → ‖Fa ξ - Fb ξ‖ ≤ δ)
    (ia : Integrable fun ξ => ‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2) (ib : Integrable fun ξ => ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2)
    (wa : ∫ ξ, ‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2 ≤ W) (wb : ∫ ξ, ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2 ≤ W) :
    ∫ ξ, ‖Fa ξ - Fb ξ‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : E) ρ) * δ ^ 2 + 4 * W / ρ ^ 2 := by
  have i3 : Integrable ((Metric.closedBall (0 : E) ρ).indicator fun _ => δ ^ 2) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have i4 : Integrable fun ξ => 2 / ρ ^ 2 * (‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2) :=
    (ia.add ib).const_mul (2 / ρ ^ 2)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  calc ∫ ξ, ‖Fa ξ - Fb ξ‖ ^ 2
      ≤ ∫ ξ, ((Metric.closedBall (0 : E) ρ).indicator (fun _ => δ ^ 2) ξ +
          2 / ρ ^ 2 * (‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (i3.add i4) (Filter.Eventually.of_forall fun ξ => ?_)
        have hnn : 0 ≤ 2 / ρ ^ 2 * (‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2) := by
          positivity
        by_cases hξ : ‖ξ‖ ≤ ρ
        · have hm : ξ ∈ Metric.closedBall (0 : E) ρ := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hξ
          simp only [Set.indicator_of_mem hm]
          have := hin ξ hξ
          have : ‖Fa ξ - Fb ξ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          linarith
        · have hm : ξ ∉ Metric.closedBall (0 : E) ρ := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hξ
          simp only [Set.indicator_of_notMem hm, zero_add]
          have hξ2 : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ.le (not_le.1 hξ).le 2
          have h1 : ‖Fa ξ - Fb ξ‖ ^ 2 ≤ 2 * ‖Fa ξ‖ ^ 2 + 2 * ‖Fb ξ‖ ^ 2 := by
            have h := norm_sub_le (Fa ξ) (Fb ξ)
            have h' : ‖Fa ξ - Fb ξ‖ ^ 2 ≤ (‖Fa ξ‖ + ‖Fb ξ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
            nlinarith [sq_nonneg (‖Fa ξ‖ - ‖Fb ξ‖)]
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ2]
          nlinarith [sq_nonneg ‖Fa ξ‖, sq_nonneg ‖Fb ξ‖]
    _ = volume.real (Metric.closedBall (0 : E) ρ) * δ ^ 2 +
          2 / ρ ^ 2 * ((∫ ξ, ‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2) + ∫ ξ, ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2) := by
        rw [integral_add i3 i4, integral_const_mul, integral_add ia ib,
          integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (Metric.closedBall (0 : E) ρ) * δ ^ 2 + 4 * W / ρ ^ 2 := by
        have : 2 / ρ ^ 2 * ((∫ ξ, ‖ξ‖ ^ 2 * ‖Fa ξ‖ ^ 2) + ∫ ξ, ‖ξ‖ ^ 2 * ‖Fb ξ‖ ^ 2) ≤
            2 / ρ ^ 2 * (W + W) := by gcongr
        linarith [show 2 / ρ ^ 2 * (W + W) = 4 * W / ρ ^ 2 by ring]

open Filter Topology in
/-- **Local Rellich compactness.** A sequence in `H¹` of functions that vanish, together
with their weak gradients, outside a fixed ball and whose `L²` norms and gradient `L²` norms
are uniformly bounded has a subsequence that converges in `L²`. -/
theorem exists_subseq_tendsto_of_hasWeakGrad {u : ℕ → E → ℝ} {g : ℕ → E → E}
    (h : ∀ k, HasWeakGrad (u k) (g k)) {R C : ℝ}
    (hu : ∀ k x, R < ‖x‖ → u k x = 0) (hg : ∀ k x, R < ‖x‖ → g k x = 0)
    (hbu : ∀ k, ∫ x, u k x ^ 2 ≤ C) (hbg : ∀ k, ∫ x, ‖g k x‖ ^ 2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Lp ℝ 2 (volume : Measure E),
      Tendsto (fun k => (h (φ k)).memLp.toLp (u (φ k))) atTop (𝓝 v) := by
  set U : ℕ → E → ℂ := fun k x => (u k x : ℂ)
  set F : ℕ → E → ℂ := fun k => 𝓕 (U k)
  have hU2 : ∀ k, MemLp (U k) 2 := fun k => (h k).memLp.ofReal
  have hU1 : ∀ k, Integrable (U k) := fun k =>
    integrable_of_memLp_two_of_vanishing (R := R) (hU2 k) fun x hx => by simp [U, hu k x hx]
  have hnU : ∀ k x, ‖U k x‖ ^ 2 = u k x ^ 2 := fun k x => by simp [U, sq_abs]
  set A := C + volume.real (Metric.closedBall (0 : E) R)
  have hL1 : ∀ k, ∫ x, ‖U k x‖ ≤ A := fun k => by
    refine (integral_norm_le_of_vanishing (R := R) (hU2 k)
      fun x hx => by simp [U, hu k x hx]).trans ?_
    simp_rw [hnU]; linarith [hbu k]
  have hA : ∀ k ξ, ‖F k ξ‖ ≤ A := fun k ξ =>
    (Real.norm_fourier_le_integral_norm _ _).trans (hL1 k)
  have hC : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (u 0 x)).trans (hbu 0)
  have hA0 : 0 ≤ A := add_nonneg hC measureReal_nonneg
  set Λ := 2 * Real.pi * |R| * A
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ : ∀ k ξ η, ‖F k ξ - F k η‖ ≤ Λ * dist ξ η := fun k ξ η => by
    refine (norm_fourier_sub_le (R := R) (hU1 k) (fun x hx => by simp [U, hu k x hx]) ξ η).trans ?_
    rw [dist_eq_norm]
    have h1 : 2 * Real.pi * R * ‖ξ - η‖ ≤ 2 * Real.pi * |R| * ‖ξ - η‖ := by
      gcongr; exact le_abs_self R
    have h2 : 0 ≤ ∫ x, ‖U k x‖ := integral_nonneg fun _ => norm_nonneg _
    calc 2 * Real.pi * R * ‖ξ - η‖ * ∫ x, ‖U k x‖
        ≤ 2 * Real.pi * |R| * ‖ξ - η‖ * ∫ x, ‖U k x‖ := by gcongr
      _ ≤ 2 * Real.pi * |R| * ‖ξ - η‖ * A := by gcongr; exact hL1 k
      _ = Λ * ‖ξ - η‖ := by ring
  set W := C / (2 * Real.pi) ^ 2
  have hW : ∀ k, Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖F k ξ‖ ^ 2) ∧
      ∫ ξ, ‖ξ‖ ^ 2 * ‖F k ξ‖ ^ 2 ≤ W := fun k => by
    obtain ⟨hi, he⟩ := (h k).integral_norm_sq_mul_fourier (hu k) (hg k)
    exact ⟨hi, he.le.trans (div_le_div_of_nonneg_right (hbg k) (by positivity))⟩
  obtain ⟨φ, hφ, hcauchy⟩ := exists_subseq_cauchySeq_comp hA (TopologicalSpace.denseSeq E)
  refine ⟨φ, hφ, cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)⟩
  -- choose the radius and the closeness on the ball
  set M := 4 * W + 1
  have hM : 0 < M := by positivity
  set ρ := 4 * M / ε ^ 2 + 1
  have hρ : 1 ≤ ρ := by simp only [ρ]; linarith [show 0 ≤ 4 * M / ε ^ 2 by positivity]
  have hρ0 : 0 < ρ := by linarith
  set V := volume.real (Metric.closedBall (0 : E) ρ)
  set δ := ε / (2 * Real.sqrt (V + 1))
  have hV : 0 ≤ V := measureReal_nonneg
  have hsq : 0 < Real.sqrt (V + 1) := Real.sqrt_pos.2 (by linarith)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_lt (F := fun k => F (φ k)) hΛ0
    (fun k => hΛ (φ k)) (TopologicalSpace.denseRange_denseSeq E) hcauchy
    (isCompact_closedBall (0 : E) ρ) hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  -- the `L²` distance through Plancherel
  have hD : dist ((h (φ m)).memLp.toLp (u (φ m))) ((h (φ n)).memLp.toLp (u (φ n))) ^ 2 =
      ∫ ξ, ‖F (φ m) ξ - F (φ n) ξ‖ ^ 2 := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_sq_eq_integral_real]
    have e1 : ∫ x, (((h (φ m)).memLp.sub (h (φ n)).memLp).toLp (u (φ m) - u (φ n)) : E → ℝ) x ^ 2
        = ∫ x, ‖U (φ m) x - U (φ n) x‖ ^ 2 := by
      refine integral_congr_ae ((((h (φ m)).memLp.sub (h (φ n)).memLp).coeFn_toLp).mono
        fun x hx => ?_)
      simp only [hx, Pi.sub_apply, U, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [e1, ← integral_norm_sq_fourier (f := fun x => U (φ m) x - U (φ n) x)
      ((hU1 _).sub (hU1 _)) ((hU2 _).sub (hU2 _))]
    simp_rw [fourier_sub_apply (hU1 (φ m)) (hU1 (φ n))]
    rfl
  have hbound := integral_norm_sq_sub_le hρ0
    (fun ξ hξ => (hN m hm n hn ξ (by simpa using hξ)).le)
    (hW (φ m)).1 (hW (φ n)).1 (hW (φ m)).2 (hW (φ n)).2
  have hδ2 : V * δ ^ 2 < ε ^ 2 / 2 := by
    have : δ ^ 2 = ε ^ 2 / (4 * (V + 1)) := by
      simp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [this, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos hε]
  have hW2 : 4 * W / ρ ^ 2 < ε ^ 2 / 2 := by
    have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
    have h1 : 4 * W / ρ ^ 2 ≤ M / ρ := by
      rw [div_le_div_iff₀ (by positivity) hρ0]
      have : 0 ≤ W := by positivity
      nlinarith
    have h2 : M / ρ < ε ^ 2 / 2 := by
      rw [div_lt_div_iff₀ hρ0 (by norm_num)]
      have : ε ^ 2 * ρ = 4 * M + ε ^ 2 := by
        simp only [ρ]; field_simp
      nlinarith [sq_pos_of_pos hε]
    linarith
  have hd2 : dist ((h (φ m)).memLp.toLp (u (φ m))) ((h (φ n)).memLp.toLp (u (φ n))) ^ 2
      < ε ^ 2 := by rw [hD]; linarith
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hd2

end ConcentrationCompactness
