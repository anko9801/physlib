/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PhyslibAlpha.Mathematics.Variational.WeakGradient

/-!
# Local Rellich compactness

## A. Plancherel for integrable square-integrable functions
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff RealInnerProductSpace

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

end ConcentrationCompactness
