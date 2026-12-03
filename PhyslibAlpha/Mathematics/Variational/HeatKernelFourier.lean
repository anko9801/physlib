/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The heat kernel form on the Fourier side

The Gaussian quadratic form of an `L²` function is the damped `L²` norm of its Fourier transform.

## i. Overview

For `s > 0` let `g_s(x) = (π / s)^{d/2} e^{-π²‖x‖²/s}`, whose Fourier transform is the heat
multiplier `e^{-s‖ξ‖²}`. For every `f ∈ L²` and every `x`, the convolution `(g_s * f)(x)` is the
pairing of `f` with a translated Gaussian. By unitarity of the `L²` Fourier transform it equals
the inverse Fourier integral of `e^{-s‖ξ‖²} 𝓕 f(ξ)`, which is integrable and square integrable.
The inverse `L²` Fourier transform of an integrable square-integrable function is represented by
its pointwise inverse Fourier integral, which is checked against smooth compactly supported test
functions. Pairing once more with `f` gives
`∫∫ conj(f(x)) g_s(x - y) f(y) dy dx = ∫ e^{-s‖ξ‖²} |𝓕 f(ξ)|² dξ`.

## ii. Key results

- `coeFn_fourierInv_toLp` : the inverse `L²` Fourier transform of an integrable
  square-integrable function is its pointwise inverse Fourier integral.
- `integral_heatKernel_mul` : `g_s * f = 𝓕⁻(e^{-s‖·‖²} 𝓕 f)` pointwise.
- `integral_inner_heatKernel` : the Gaussian quadratic form on the Fourier side.
- `integral_mul_heatKernel_conv` : the same identity for a real square-integrable function.

## iii. Table of contents

- A. The inverse Fourier transform of integrable square-integrable functions
- B. The Gaussian kernel
- C. The heat kernel form of a real function

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Sec. 5.3 and 7.9.
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory FourierTransform SchwartzMap Complex
open scoped ContDiff RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## A. The inverse Fourier transform of integrable square-integrable functions -/

/-- A smooth compactly supported real function as a complex Schwartz function. -/
def realTestSchwartz {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    𝓢(V, ℂ) :=
  (hgc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma realTestSchwartz_apply {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x : V) : realTestSchwartz hg hgc x = (g x : ℂ) := rfl

/-- For an integrable square-integrable `F`, the inverse `L²` Fourier transform of `F` is
represented by the pointwise inverse Fourier integral of `F`. -/
lemma coeFn_fourierInv_toLp {F : V → ℂ} (h1 : Integrable F) (h2 : MemLp F 2) :
    ((𝓕⁻ (h2.toLp F) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕⁻ F := by
  have hc : Continuous (𝓕⁻ F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (-innerSL ℝ (E := V)).continuous₂ h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ (h2.toLp F) : Lp ℂ 2 (volume : Measure V))).locallyIntegrable (by norm_num))
    hc.locallyIntegrable fun g hg hgc => ?_
  set G := realTestSchwartz hg hgc
  have lhs : ∫ x, g x • ((𝓕⁻ (h2.toLp F) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
      Lp.toTemperedDistribution (𝓕⁻ (h2.toLp F)) G := by
    rw [Lp.toTemperedDistribution_apply]; rfl
  rw [lhs, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (𝓕⁻ G) x • (h2.toLp F : V → ℂ) x = ∫ x, (𝓕⁻ G) x • F x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e1]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -innerₗ V) Real.continuous_fourierChar
    (-innerSL ℝ (E := V)).continuous₂ h1 G.integrable
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y; simp [real_inner_comm]
  rw [hflip] at this
  calc ∫ x, (𝓕⁻ G) x • F x = ∫ x, F x • (𝓕⁻ (G : V → ℂ)) x := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm, SchwartzMap.fourierInv_coe]
    _ = ∫ ξ, (𝓕⁻ F) ξ • G ξ := this.symm
    _ = ∫ ξ, g ξ • 𝓕⁻ F ξ := by
        congr 1; funext ξ; rw [realTestSchwartz_apply, Complex.real_smul, smul_eq_mul, mul_comm]

/-- The pairing with an inverse Fourier transform on `L²`: `⟪𝓕⁻ f, g⟫ = ⟪f, 𝓕 g⟫`. -/
lemma inner_fourierInv_eq (f g : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (𝓕⁻ f) g = inner ℂ f (𝓕 g) := by
  rw [← Lp.inner_fourier_eq (𝓕⁻ f) g, FourierTransform.fourier_fourierInv_eq]

/-! ## B. The Gaussian kernel -/

/-- The Fourier multiplier `e^{-s‖ξ‖²}` of the heat semigroup at time `s / (4π²)`. -/
def heatMultiplier (s : ℝ) (ξ : V) : ℝ := Real.exp (-s * ‖ξ‖ ^ 2)

/-- The Gaussian kernel `(π / s)^{d/2} e^{-π²‖x‖²/s}` whose Fourier transform is
`heatMultiplier s`. -/
def heatKernel (s : ℝ) (x : V) : ℝ :=
  (Real.pi / s) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2 / s)

/-- The heat multiplier twisted by the character `e^{-2πi⟪x, ξ⟫}`. -/
def twistedMultiplier (s : ℝ) (x ξ : V) : ℂ :=
  cexp (-(s : ℂ) * ‖ξ‖ ^ 2 + 2 * Real.pi * Complex.I * ⟪-x, ξ⟫)

lemma integrable_twistedMultiplier {s : ℝ} (hs : 0 < s) (x : V) :
    Integrable (twistedMultiplier s x) := by
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (s : ℂ))
    (by simpa using hs) (2 * Real.pi * Complex.I) (-x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_twistedMultiplier (s : ℝ) (x ξ : V) :
    ‖twistedMultiplier s x ξ‖ = heatMultiplier s ξ := by
  rw [twistedMultiplier, Complex.norm_exp, heatMultiplier]
  congr 1
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]

lemma memLp_twistedMultiplier {s : ℝ} (hs : 0 < s) (x : V) :
    MemLp (twistedMultiplier s x) 2 := by
  have hm := (integrable_twistedMultiplier hs x).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have h2 := integrable_twistedMultiplier (by positivity : 0 < 2 * s) x
  refine h2.norm.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [norm_twistedMultiplier, heatMultiplier, sq, ← Real.exp_add]
  ring_nf

/-- The inverse Fourier transform of the twisted multiplier is the translated Gaussian. -/
lemma fourierInv_twistedMultiplier {s : ℝ} (hs : 0 < s) (x y : V) :
    𝓕⁻ (twistedMultiplier s x) y = (heatKernel s (y - x) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg]
  unfold twistedMultiplier
  rw [fourier_gaussian_innerProductSpace' (b := (s : ℂ)) (by simpa using hs), heatKernel,
    show -x - -y = y - x by abel]
  push_cast
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma conj_twistedMultiplier (s : ℝ) (x ξ : V) :
    (starRingEnd ℂ) (twistedMultiplier s x ξ) =
      cexp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) * (heatMultiplier s ξ : ℂ) := by
  rw [twistedMultiplier, ← Complex.exp_conj, heatMultiplier, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_left, map_pow,
    real_inner_comm x ξ, map_ofNat]
  push_cast
  ring

lemma memLp_heatMultiplier {s : ℝ} (hs : 0 < s) :
    MemLp (fun ξ : V => (heatMultiplier s ξ : ℂ)) 2 :=
  (memLp_twistedMultiplier hs 0).of_le
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by rw [norm_twistedMultiplier, Complex.norm_real,
      Real.norm_eq_abs, heatMultiplier, abs_of_pos (Real.exp_pos _)])

lemma memLp_top_heatMultiplier {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun ξ : V => (heatMultiplier s ξ : ℂ)) ⊤ :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => by
      rw [Complex.norm_real, Real.norm_eq_abs, heatMultiplier, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖]))

/-- The Fourier transform of `f` damped by the heat multiplier. -/
def heatFourier (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) (ξ : V) : ℂ :=
  (heatMultiplier s ξ : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ

lemma integrable_heatFourier {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure V)) :
    Integrable (heatFourier s f) :=
  (memLp_heatMultiplier hs).integrable_mul (Lp.memLp _)

lemma memLp_heatFourier {s : ℝ} (hs : 0 ≤ s) (f : Lp ℂ 2 (volume : Measure V)) :
    MemLp (heatFourier s f) 2 :=
  (memLp_top_heatMultiplier hs).fun_mul (Lp.memLp _)

/-- Convolution with the Gaussian kernel is the inverse Fourier transform of the damped
Fourier transform: `∫ g(x - y) f(y) dy = 𝓕⁻(e^{-s‖·‖²} 𝓕 f)(x)` for every `x`. -/
lemma integral_heatKernel_mul {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure V))
    (x : V) :
    ∫ y, (heatKernel s (x - y) : ℂ) * f y = 𝓕⁻ (heatFourier s f) x := by
  set T := (memLp_twistedMultiplier hs x).toLp _
  have hT := coeFn_fourierInv_toLp (integrable_twistedMultiplier hs x)
    (memLp_twistedMultiplier hs x)
  have h := inner_fourierInv_eq T f
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h
  calc ∫ y, (heatKernel s (x - y) : ℂ) * f y
      = ∫ y, inner ℂ ((𝓕⁻ T : Lp ℂ 2 (volume : Measure V)) y) (f y) := by
        refine integral_congr_ae (hT.mono fun y hy => ?_)
        dsimp only
        rw [RCLike.inner_apply, hy, fourierInv_twistedMultiplier hs, Complex.conj_ofReal, heatKernel,
          heatKernel, ← norm_neg (y - x), neg_sub, mul_comm]
    _ = ∫ ξ, inner ℂ (T ξ) ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) := h
    _ = 𝓕⁻ (heatFourier s f) x := by
        rw [Real.fourierInv_eq']
        refine integral_congr_ae ((memLp_twistedMultiplier hs x).coeFn_toLp.mono fun ξ hξ => ?_)
        dsimp only
        rw [RCLike.inner_apply, hξ, conj_twistedMultiplier, heatFourier, smul_eq_mul]
        ring

/-- The heat kernel quadratic form on the Fourier side:
`∫∫ conj(f(x)) g(x - y) f(y) dy dx = ∫ e^{-s‖ξ‖²} |𝓕 f(ξ)|² dξ`. -/
lemma integral_inner_heatKernel {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure V)) :
    ∫ x, inner ℂ (f x) (∫ y, (heatKernel s (x - y) : ℂ) * f y) =
      ((∫ ξ, heatMultiplier s ξ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 : ℝ) : ℂ) := by
  set H := (memLp_heatFourier hs.le f).toLp _
  have hH := coeFn_fourierInv_toLp (integrable_heatFourier hs f) (memLp_heatFourier hs.le f)
  have h : inner ℂ f (𝓕⁻ H) = inner ℂ (𝓕 f) H := by
    rw [← Lp.inner_fourier_eq f (𝓕⁻ H), FourierTransform.fourier_fourierInv_eq]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h
  calc ∫ x, inner ℂ (f x) (∫ y, (heatKernel s (x - y) : ℂ) * f y)
      = ∫ x, inner ℂ (f x) ((𝓕⁻ H : Lp ℂ 2 (volume : Measure V)) x) := by
        refine integral_congr_ae (hH.mono fun x hx => ?_)
        dsimp only
        rw [hx, integral_heatKernel_mul hs]
    _ = ∫ ξ, inner ℂ ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) (H ξ) := h
    _ = ∫ ξ, ((heatMultiplier s ξ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 : ℝ) : ℂ) := by
        refine integral_congr_ae ((memLp_heatFourier hs.le f).coeFn_toLp.mono fun ξ hξ => ?_)
        dsimp only
        rw [hξ, heatFourier, RCLike.inner_apply, mul_comm, mul_left_comm, Complex.conj_mul']
        push_cast; ring
    _ = _ := integral_complex_ofReal

/-! ## C. The heat kernel form of a real function -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (x : V) : 0 ≤ heatKernel s x :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le hs) _) (Real.exp_pos _).le

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_heatKernel (s : ℝ) : Continuous (heatKernel (V := V) s) :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).div_const _))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_sub_comm (s : ℝ) (x y : V) : heatKernel s (x - y) = heatKernel s (y - x) := by
  rw [heatKernel, heatKernel, norm_sub_rev]

/-- The translated Gaussian kernel is square integrable. -/
lemma memLp_heatKernel_sub {s : ℝ} (hs : 0 < s) (x : V) :
    MemLp (fun y => heatKernel s (x - y)) 2 := by
  have hT := coeFn_fourierInv_toLp (integrable_twistedMultiplier hs x)
    (memLp_twistedMultiplier hs x)
  refine ((Lp.memLp _).ae_eq hT).of_le
    ((continuous_heatKernel s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [fourierInv_twistedMultiplier hs, Complex.norm_real, heatKernel_sub_comm]

/-- A real square-integrable function as an element of the complex `L²` space. -/
def complexL2 {f : V → ℝ} (hf : MemLp f 2) : Lp ℂ 2 (volume : Measure V) :=
  (hf.ofReal (K := ℂ)).toLp _

lemma coeFn_complexL2 {f : V → ℝ} (hf : MemLp f 2) :
    (complexL2 hf : V → ℂ) =ᵐ[volume] fun x => (f x : ℂ) :=
  (hf.ofReal (K := ℂ)).coeFn_toLp

/-- Convolution of a real function with the Gaussian kernel, on the Fourier side. -/
lemma integral_heatKernel_mul_real {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf : MemLp f 2) (x : V) :
    ((∫ y, heatKernel s (x - y) * f y : ℝ) : ℂ) = (𝓕⁻ (heatFourier s (complexL2 hf)) : V → ℂ) x := by
  rw [← integral_heatKernel_mul hs, ← integral_complex_ofReal]
  refine integral_congr_ae ((coeFn_complexL2 hf).mono fun y hy => ?_)
  dsimp only
  rw [hy]
  push_cast; rfl

/-- The convolution of a square-integrable function with the Gaussian kernel is square
integrable. -/
lemma memLp_heatKernel_conv {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf : MemLp f 2) :
    MemLp (fun x => ∫ y, heatKernel s (x - y) * f y) 2 := by
  have hH := coeFn_fourierInv_toLp (integrable_heatFourier hs (complexL2 hf))
    (memLp_heatFourier hs.le (complexL2 hf))
  have hc : Continuous (𝓕⁻ (heatFourier s (complexL2 hf)) : V → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (-innerSL ℝ (E := V)).continuous₂ (integrable_heatFourier hs (complexL2 hf))
  have heq : (fun x => ∫ y, heatKernel s (x - y) * f y) =
      fun x => ((𝓕⁻ (heatFourier s (complexL2 hf)) : V → ℂ) x).re := by
    funext x; rw [← integral_heatKernel_mul_real hs hf, Complex.ofReal_re]
  refine ((Lp.memLp _).ae_eq hH).of_le (heq ▸ (Complex.continuous_re.comp
    hc).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [← Complex.norm_real, integral_heatKernel_mul_real hs hf]

/-- The heat kernel form of a real function on the Fourier side:
`∫∫ f(x) g(x - y) f(y) dy dx = ∫ e^{-s‖ξ‖²} |𝓕 f(ξ)|² dξ`. -/
lemma integral_mul_heatKernel_conv {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf : MemLp f 2) :
    ∫ x, f x * ∫ y, heatKernel s (x - y) * f y =
      ∫ ξ, heatMultiplier s ξ * ‖(𝓕 (complexL2 hf) : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_inner_heatKernel hs, ← integral_complex_ofReal]
  refine integral_congr_ae ((coeFn_complexL2 hf).mono fun x hx => ?_)
  dsimp only
  rw [integral_heatKernel_mul hs, ← integral_heatKernel_mul_real hs hf, hx, RCLike.inner_apply,
    Complex.conj_ofReal]
  push_cast; ring

end Rearrangement
