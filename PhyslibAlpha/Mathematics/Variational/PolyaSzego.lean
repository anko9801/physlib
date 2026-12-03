/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.HeatKernelFourier
public import PhyslibAlpha.Mathematics.Variational.RieszEuclidean

/-!
# The Pólya–Szegő inequality

Symmetric decreasing rearrangement does not increase the Dirichlet energy.

## i. Overview

The Dirichlet energy of `f ∈ L²(V)` is `D(f) = ∫ |2π ξ|² |𝓕 f(ξ)|² dξ`, which is `‖∇f‖₂²` for
`f ∈ H¹`. The proof goes through the heat kernel. The Gaussian kernel `g_s` is continuous and
strictly radially decreasing, so it is its own rearrangement, and the Riesz rearrangement
inequality gives `∫∫ f g_s f ≤ ∫∫ f* g_s f*` for nonnegative `f`. On the Fourier side this reads
`∫ e^{-s‖ξ‖²} |𝓕 f|² ≤ ∫ e^{-s‖ξ‖²} |𝓕 f*|²`. The rearrangement preserves the `L²` norm, so by
Plancherel `∫ (1 - e^{-s‖ξ‖²}) / s |𝓕 f*|² ≤ ∫ (1 - e^{-s‖ξ‖²}) / s |𝓕 f|²`. As `s → 0` the
weight increases to `‖ξ‖²` from below, and Fatou's lemma gives `D(f*) ≤ D(f)`.

## ii. Key results

- `symmRearrange_radial` : a continuous strictly radially decreasing function is its own
  rearrangement.
- `integral_sq_symmRearrange` : the rearrangement preserves the `L²` norm.
- `heatForm_le_symmRearrange` : the heat kernel form increases under rearrangement.
- `dirichletEnergy_symmRearrange_le` : the Pólya–Szegő inequality.

## iii. Table of contents

- A. Rearrangement of strictly radially decreasing functions
- B. The `L²` norm of the rearrangement
- C. The heat kernel form increases under rearrangement
- D. The Dirichlet energy

## iv. References

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Lemma 7.17 and Sec. 3.4.
- G. Pólya and G. Szegő, *Isoperimetric Inequalities in Mathematical Physics*, Princeton
  University Press (1951).
-/

@[expose] public noncomputable section

namespace Rearrangement

open MeasureTheory Set Metric Filter Topology FourierTransform
open scoped ENNReal RealInnerProductSpace

/-! ## A. Rearrangement of strictly radially decreasing functions -/

section Radial

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] (μ : Measure F) [μ.IsAddHaarMeasure]
  {φ : ℝ → ℝ}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Nontrivial F] in
lemma exists_ball_subset_setOf_lt (hφ : StrictAntiOn φ (Ici 0)) (hc : Continuous φ) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : t < φ ρ) : ∃ r, ρ < r ∧ ball (0 : F) r ⊆ {y | t < φ ‖y‖} := by
  have h : ∀ᶠ r in 𝓝[>] ρ, t < φ r :=
    ((hc.tendsto ρ).eventually (lt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hρr⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r, hρr, fun y hy => ?_⟩
  rw [mem_ball_zero_iff] at hy
  exact hr.trans (hφ (norm_nonneg y) (hρ.trans hρr.le) hy)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Nontrivial F] in
lemma setOf_lt_subset_ball (hφ : StrictAntiOn φ (Ici 0)) {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (ht : φ ρ ≤ t) : {y : F | t < φ ‖y‖} ⊆ ball 0 ρ := fun y hy => by
  rw [mem_ball_zero_iff]
  by_contra h
  exact (hφ.antitoneOn hρ (norm_nonneg y) (not_lt.1 h)).trans ht |>.not_gt hy

/-- A continuous strictly radially decreasing function is its own symmetric decreasing
rearrangement. -/
lemma symmRearrange_radial (hφ : StrictAntiOn φ (Ici 0)) (hc : Continuous φ) {t₀ : ℝ}
    (ht₀ : distribution μ (fun x : F => φ ‖x‖) t₀ ≠ ⊤) (x : F) :
    symmRearrange μ (fun x : F => φ ‖x‖) x = φ ‖x‖ := by
  have hm : Measurable fun x : F => φ ‖x‖ := hc.measurable.comp measurable_norm
  have key : ∀ t, t < φ ‖x‖ ↔ μ (ball (0 : F) ‖x‖) < distribution μ (fun x : F => φ ‖x‖) t := by
    intro t
    constructor
    · intro ht
      obtain ⟨r, hr, hsub⟩ := exists_ball_subset_setOf_lt (F := F) hφ hc (norm_nonneg x) ht
      exact (measure_ball_lt_measure_ball μ (norm_nonneg x) hr).trans_le (measure_mono hsub)
    · intro h
      by_contra ht
      exact (measure_mono (setOf_lt_subset_ball hφ (norm_nonneg x) (not_lt.1 ht))).not_gt h
  by_cases hx : x = 0
  · subst hx
    have hset : {t | μ (ball (0 : F) ‖(0 : F)‖) < distribution μ (fun x : F => φ ‖x‖) t} =
        Iio (φ ‖(0 : F)‖) := by
      ext t; exact (key t).symm
    rw [symmRearrange, hset, csSup_Iio]
  · refine le_antisymm (le_of_forall_lt fun t ht => (key t).2 ?_)
      (le_of_forall_lt fun t ht => ?_)
    · exact (lt_symmRearrange_iff hm ht₀ hx t).1 ht
    · exact (lt_symmRearrange_iff hm ht₀ hx t).2 ((key t).1 ht)

end Radial

/-! ## B. The `L²` norm of the rearrangement -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  [μ.IsAddHaarMeasure] in
/-- The integral of `f²` only depends on the distribution function of `f ≥ 0`. -/
lemma lintegral_sq_eq_distribution {g : E → ℝ} (hg : 0 ≤ g) (hgm : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = ∫⁻ t in Ioi 0, distribution μ g (Real.sqrt t) := by
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun x => by positivity)
    (hgm.pow_const 2).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ← Real.sqrt_lt_sqrt_iff (le_of_lt ht),
    Real.sqrt_sq (hg x)]

lemma lintegral_sq_symmRearrange (hf : 0 ≤ f) (hfm : Measurable f) {t₀ : ℝ}
    (ht₀ : distribution μ f t₀ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (symmRearrange μ f x ^ 2) ∂μ = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [lintegral_sq_eq_distribution (symmRearrange_nonneg hf) (measurable_symmRearrange hfm ht₀),
    lintegral_sq_eq_distribution hf hfm]
  simp only [distribution, measure_lt_symmRearrange hfm ht₀]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  [μ.IsAddHaarMeasure] in
/-- A square-integrable function has a level set of finite measure. -/
lemma distribution_ne_top_of_memLp (hf : MemLp f 2 μ) : distribution μ f 1 ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hf.meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (ε := 1) one_ne_zero).ne (measure_mono fun x hx => ?_)
  have : (1 : ℝ) ≤ ‖f x‖ := (le_of_lt hx).trans (Real.le_norm_self _)
  exact_mod_cast this

lemma integrable_sq_symmRearrange (hf : 0 ≤ f) (hfm : Measurable f) (hf2 : MemLp f 2 μ) :
    Integrable (fun x => symmRearrange μ f x ^ 2) μ := by
  have hfi := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).1 hf2
  have h0 : ∀ g : E → ℝ, 0 ≤ᵐ[μ] fun x => g x ^ 2 := fun g =>
    Eventually.of_forall fun x => sq_nonneg _
  refine ⟨((measurable_symmRearrange hfm (distribution_ne_top_of_memLp hf2)).pow_const
    2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (h0 _)).2 ?_⟩
  rw [lintegral_sq_symmRearrange hf hfm (distribution_ne_top_of_memLp hf2)]
  exact (hasFiniteIntegral_iff_ofReal (h0 _)).1 hfi.2

/-- The symmetric decreasing rearrangement of a nonnegative square-integrable function is
square integrable. -/
lemma memLp_symmRearrange (hf : 0 ≤ f) (hfm : Measurable f) (hf2 : MemLp f 2 μ) :
    MemLp (symmRearrange μ f) 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_symmRearrange hfm
    (distribution_ne_top_of_memLp hf2)).aestronglyMeasurable).2
    (integrable_sq_symmRearrange hf hfm hf2)

/-- The rearrangement preserves the `L²` norm. -/
lemma integral_sq_symmRearrange (hf : 0 ≤ f) (hfm : Measurable f) (hf2 : MemLp f 2 μ) :
    ∫ x, symmRearrange μ f x ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ := by
  have hm := measurable_symmRearrange hfm (distribution_ne_top_of_memLp hf2)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      (hm.pow_const 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      (hfm.pow_const 2).aestronglyMeasurable,
    lintegral_sq_symmRearrange hf hfm (distribution_ne_top_of_memLp hf2)]

end Norm

/-! ## C. The heat kernel form increases under rearrangement -/

section Heat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier-side heat kernel form `∫ e^{-s‖ξ‖²} |𝓕 f(ξ)|² dξ`. -/
def heatForm (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ :=
  ∫ ξ, heatMultiplier s ξ * ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2

/-- The Riesz functional of the Gaussian kernel is the Fourier-side heat kernel form. -/
lemma riesz_heatKernel {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf0 : 0 ≤ f) (hf : MemLp f 2) :
    riesz volume f (heatKernel s) f = ENNReal.ofReal (heatForm s (complexL2 hf)) := by
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (heatKernel s (x - y)) * ENNReal.ofReal (f y) =
      ENNReal.ofReal (∫ y, heatKernel s (x - y) * f y) := fun x => by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun y => heatKernel s (x - y) * f y)
      ((memLp_heatKernel_sub hs x).integrable_mul hf)
      (Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg hs.le _) (hf0 y))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (heatKernel_nonneg hs.le _)).symm
  rw [heatForm, ← integral_mul_heatKernel_conv hs hf, riesz]
  simp_rw [hin]
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => f x * ∫ y, heatKernel s (x - y) * f y)
    (hf.integrable_mul (memLp_heatKernel_conv hs hf))
    (Eventually.of_forall fun x => mul_nonneg (hf0 x) (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg hs.le _) (hf0 y)))]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (hf0 x)).symm

/-- The radial profile of the Gaussian kernel. -/
def heatProfile (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s r : ℝ) : ℝ :=
  (Real.pi / s) ^ (Module.finrank ℝ V / 2 : ℝ) * Real.exp (-Real.pi ^ 2 * r ^ 2 / s)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma heatKernel_eq_heatProfile (s : ℝ) : heatKernel (V := V) s = fun x => heatProfile V s ‖x‖ :=
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma strictAntiOn_heatProfile {s : ℝ} (hs : 0 < s) : StrictAntiOn (heatProfile V s) (Ici 0) :=
  fun a ha b _ hab => by
    have h1 := pow_lt_pow_left₀ hab ha two_ne_zero
    have h2 : 0 < Real.pi ^ 2 := by positivity
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by nlinarith) hs))
      (Real.rpow_pos_of_pos (by positivity) _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_heatProfile (s : ℝ) : Continuous (heatProfile V s) :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_pow 2)).div_const _))

lemma distribution_heatKernel_ne_top {s : ℝ} (hs : 0 < s) :
    distribution volume (heatKernel (V := V) s) (heatProfile V s 1) ≠ ⊤ := by
  rw [heatKernel_eq_heatProfile]
  exact ne_top_of_le_ne_top measure_ball_lt_top.ne
    (measure_mono (setOf_lt_subset_ball (strictAntiOn_heatProfile hs) zero_le_one le_rfl))

variable [Nontrivial V]

/-- The Gaussian kernel is its own symmetric decreasing rearrangement. -/
lemma symmRearrange_heatKernel {s : ℝ} (hs : 0 < s) :
    symmRearrange volume (heatKernel (V := V) s) = heatKernel s := by
  have h := distribution_heatKernel_ne_top (V := V) hs
  rw [heatKernel_eq_heatProfile] at h ⊢
  exact funext (symmRearrange_radial volume (strictAntiOn_heatProfile hs)
    (continuous_heatProfile s) h)

/-- The heat kernel form increases under symmetric decreasing rearrangement. -/
lemma heatForm_le_symmRearrange {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf0 : 0 ≤ f)
    (hfm : Measurable f) (hf : MemLp f 2) :
    heatForm s (complexL2 hf) ≤ heatForm s (complexL2 (memLp_symmRearrange hf0 hfm hf)) := by
  have h := riesz_le_symmRearrange_of_innerProductSpace volume hf0
    (heatKernel_nonneg hs.le) hf0 hfm (continuous_heatKernel s).measurable hfm
    (distribution_ne_top_of_memLp hf) (distribution_heatKernel_ne_top hs)
    (distribution_ne_top_of_memLp hf)
  rw [symmRearrange_heatKernel hs, riesz_heatKernel hs hf0 hf,
    riesz_heatKernel hs (symmRearrange_nonneg hf0) (memLp_symmRearrange hf0 hfm hf)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).1 h

end Heat

/-! ## D. The Dirichlet energy -/

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Dirichlet energy `∫ |2π ξ|² |𝓕 f(ξ)|² dξ` of `f ∈ L²`, which is `‖∇f‖₂²` when `f`
lies in the Sobolev space `H¹`. -/
def dirichletEnergy (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) *
    ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2

lemma Lp.norm_sq_eq_integral_norm_sq (f : Lp ℂ 2 (volume : Measure V)) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : V → ℂ) x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
  have : ∀ x, inner ℂ ((f : V → ℂ) x) ((f : V → ℂ) x) = ((‖(f : V → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    fun x => by simp [inner_self_eq_norm_sq_to_K]
  simp_rw [this]
  rw [integral_complex_ofReal]
  rfl

lemma integrable_norm_sq_Lp (f : Lp ℂ 2 (volume : Measure V)) :
    Integrable fun x => ‖(f : V → ℂ) x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

lemma norm_sq_complexL2 {f : V → ℝ} (hf : MemLp f 2) : ‖complexL2 hf‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ((coeFn_complexL2 hf).mono fun x hx => ?_)
  simp [hx]

/-- The relative defect `(1 - e^{-s r}) / s` of the heat multiplier is at most `r`. -/
lemma heatDefect_le {s : ℝ} (hs : 0 < s) {r : ℝ} : (1 - Real.exp (-s * r)) / s ≤ r := by
  rw [div_le_iff₀ hs]
  have := Real.add_one_le_exp (-s * r)
  linarith

/-- The relative defect `(1 - e^{-s r}) / s` tends to `r` along `s = 1 / (n + 1)`. -/
lemma tendsto_heatDefect (r : ℝ) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-(1 / ((n : ℝ) + 1)) * r)) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 r) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * r)) (-r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const r).exp
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'⟩
  have := (hd.tendsto_slope_zero.comp hs).neg
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, Function.comp_def, smul_eq_mul,
    neg_neg] at this
  refine this.congr fun n => ?_
  rw [div_eq_inv_mul]
  ring

/-- The heat defect `∫ (2π)² (1 - e^{-s‖ξ‖²}) / s |𝓕 f|²` in terms of the heat kernel form. -/
lemma lintegral_heatDefect {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure V)) :
    ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi) ^ 2 * ((1 - heatMultiplier s ξ) / s)) *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi) ^ 2 * ((‖f‖ ^ 2 - heatForm s f) / s)) := by
  set F := (𝓕 f : Lp ℂ 2 (volume : Measure V))
  have hw : ∀ ξ : V, 0 ≤ (2 * Real.pi) ^ 2 * ((1 - heatMultiplier s ξ) / s) := fun ξ =>
    mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
      (by nlinarith [sq_nonneg ‖ξ‖]))) hs.le)
  have hi1 := integrable_norm_sq_Lp F
  have hi2 : Integrable fun ξ => heatMultiplier s ξ * ‖F ξ‖ ^ 2 :=
    hi1.bdd_mul (f := fun ξ => heatMultiplier s ξ) (c := 1) (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, heatMultiplier, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖]))
  have heq : ∀ ξ, (2 * Real.pi) ^ 2 * ((1 - heatMultiplier s ξ) / s) * ‖F ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 / s * (‖F ξ‖ ^ 2 - heatMultiplier s ξ * ‖F ξ‖ ^ 2) := fun ξ => by
    field_simp
  calc _ = ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi) ^ 2 * ((1 - heatMultiplier s ξ) / s) *
        ‖F ξ‖ ^ 2) := lintegral_congr fun ξ => by
          rw [ENNReal.ofReal_mul (hw ξ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ ξ, (2 * Real.pi) ^ 2 * ((1 - heatMultiplier s ξ) / s) *
        ‖F ξ‖ ^ 2) := by
          simp_rw [heq]
          exact (ofReal_integral_eq_lintegral_ofReal ((hi1.sub hi2).const_mul _)
            (Eventually.of_forall fun ξ => by
              have := mul_nonneg (hw ξ) (sq_nonneg ‖F ξ‖)
              rwa [heq] at this)).symm
    _ = _ := by
          simp_rw [heq]
          rw [integral_const_mul, integral_sub hi1 hi2, ← Lp.norm_sq_eq_integral_norm_sq,
            Lp.norm_fourier_eq, heatForm]
          ring_nf
          rfl

/-- If two `L²` functions have the same norm and the heat kernel form of `u` dominates that of
`v` at all times, then the Dirichlet energy of `u` is at most that of `v`. -/
lemma dirichletEnergy_le_of_heatForm_le {u v : Lp ℂ 2 (volume : Measure V)} (hn : ‖u‖ = ‖v‖)
    (hH : ∀ s, 0 < s → heatForm s v ≤ heatForm s u) : dirichletEnergy u ≤ dirichletEnergy v := by
  set w : ℕ → V → ℝ := fun n ξ =>
    (2 * Real.pi) ^ 2 * ((1 - heatMultiplier (1 / ((n : ℝ) + 1)) ξ) / (1 / ((n : ℝ) + 1)))
  have hs : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hJ : ∀ n, ∫⁻ ξ, ENNReal.ofReal (w n ξ) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 ≤
      ∫⁻ ξ, ENNReal.ofReal (w n ξ) * ‖(𝓕 v : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := fun n => by
    rw [lintegral_heatDefect (hs n), lintegral_heatDefect (hs n), hn]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [hH _ (hs n)]) (hs n).le) (sq_nonneg _))
  have hlim : ∀ (g : Lp ℂ 2 (volume : Measure V)) (ξ : V),
      Tendsto (fun n => ENNReal.ofReal (w n ξ) * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2)
        atTop (𝓝 (ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2) *
          ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2)) := fun g ξ => by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr (by simp))
    rw [mul_pow]
    exact (tendsto_heatDefect (‖ξ‖ ^ 2)).const_mul _
  have hmeas : ∀ n, AEMeasurable fun ξ =>
      ENNReal.ofReal (w n ξ) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2 := fun n =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.sub
      (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2)))).div_const
        _))).aemeasurable.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
  calc dirichletEnergy u
      = ∫⁻ ξ, liminf (fun n => ENNReal.ofReal (w n ξ) *
          ‖(𝓕 u : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2) atTop :=
        lintegral_congr fun ξ => ((hlim u ξ).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (w n ξ) *
          ‖(𝓕 u : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (w n ξ) *
          ‖(𝓕 v : Lp ℂ 2 (volume : Measure V)) ξ‖ₑ ^ 2) atTop :=
        liminf_le_liminf (Eventually.of_forall hJ)
    _ ≤ dirichletEnergy v := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
        lintegral_mono fun ξ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (heatDefect_le (hs n)) (sq_nonneg _))) _)

variable [Nontrivial V]

/-- **The Pólya–Szegő inequality**: the symmetric decreasing rearrangement of a nonnegative
square-integrable function on a finite-dimensional real inner product space does not increase
the Dirichlet energy `∫ |2π ξ|² |𝓕 f(ξ)|² dξ = ‖∇f‖₂²`. -/
theorem dirichletEnergy_symmRearrange_le {f : V → ℝ} (hf0 : 0 ≤ f) (hfm : Measurable f)
    (hf : MemLp f 2) :
    dirichletEnergy (complexL2 (memLp_symmRearrange hf0 hfm hf)) ≤
      dirichletEnergy (complexL2 hf) := by
  refine dirichletEnergy_le_of_heatForm_le ?_ fun s hs => heatForm_le_symmRearrange hs hf0 hfm hf
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_complexL2, norm_sq_complexL2,
    integral_sq_symmRearrange hf0 hfm hf]

end Energy

end Rearrangement
