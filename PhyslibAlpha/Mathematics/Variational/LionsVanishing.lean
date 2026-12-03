/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.H1Compactness

/-!
# Lions' vanishing lemma

A bounded sequence in `H¹` whose `L²` mass in every unit ball tends to zero uniformly tends to
zero in `L⁴`, in the dimensions where `(1 + ‖ξ‖²)⁻¹` is integrable (dimension one). This rules
out the vanishing alternative in the concentration-compactness method for energies with a
quartic interaction.

## i. Overview

For `u ∈ H¹` vanishing outside a ball, the Fourier transform is integrable by the weighted
Cauchy–Schwarz inequality `(∫ |û|)² ≤ (∫ (1 + ‖ξ‖²) |û|²) (∫ (1 + ‖ξ‖²)⁻¹)`, and the weighted
Plancherel identity of `Rellich` bounds the first factor by the `H¹` norm. Fourier inversion
then bounds `u` almost everywhere by `∫ |û|`, so `u² ≤ K ‖u‖²_{H¹}`. Applied to `χ_y u` for
a cutoff `χ_y` equal to one on the unit ball around `y`, this bounds `u²` on that ball by the
`H¹` norm of `u` on the ball of radius two. Hence `∫_{B(y,1)} u⁴ ≤ C ε ‖u‖²_{H¹(B(y,2))}`,
and integrating in `y` with Tonelli's theorem gives `∫ u⁴ ≤ C' ε ‖u‖²_{H¹}`.

Mathlib's inverse `L²` Fourier transform is defined by extension from Schwartz functions, so
section A identifies it with the inverse Fourier integral on `L¹ ∩ L²`, as `Rellich` does for
the forward transform.

## ii. Key results

- `coeFn_fourierInv_toLp` : the inverse `L²` Fourier transform of an `L¹ ∩ L²` function is its
  inverse Fourier integral.
- `HasWeakGrad.ae_sq_le_local` : the local `L^∞` bound by the `H¹` norm on a larger ball.
- `exists_integral_pow_four_le` : `∫ u⁴ ≤ C ε ‖u‖²_{H¹}` when every unit ball carries mass at
  most `ε`.
- `tendsto_integral_pow_four_of_vanishing` : Lions' vanishing lemma for sequences.

## iii. Table of contents

- A. Fourier inversion on `L¹ ∩ L²`
- B. A weighted Cauchy–Schwarz inequality
- C. A local `L^∞` bound in low dimension
- D. Averaging over balls
- E. Lions' vanishing lemma

## iv. References

- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part II*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984),
  223–283, Lemma I.1.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorem 8.5.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory Filter Topology FourierTransform SchwartzMap Metric
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## A. Fourier inversion on `L¹ ∩ L²` -/

/-- For an integrable square-integrable `f`, the inverse `L²` Fourier transform of `f` is
represented by the pointwise inverse Fourier integral of `f`. -/
lemma coeFn_fourierInv_toLp {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂.neg h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure E))).locallyIntegrable
      (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  set G : 𝓢(E, ℂ) := (hgc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  have lhs : ∫ x, g x • ((𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
      Lp.toTemperedDistribution (𝓕⁻ (h2.toLp f)) G := by
    rw [Lp.toTemperedDistribution_apply]; rfl
  rw [lhs, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (𝓕⁻ G) x • (h2.toLp f : E → ℂ) x = ∫ x, (𝓕⁻ G) x • f x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e1, SchwartzMap.fourierInv_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -innerₗ E) Real.continuous_fourierChar
    (innerSL ℝ (E := E)).continuous₂.neg h1 G.integrable
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y; simp [real_inner_comm]
  rw [hflip] at this
  calc ∫ x, (𝓕⁻ (G : E → ℂ)) x • f x = ∫ x, f x • (𝓕⁻ (G : E → ℂ)) x := by
        congr 1; funext x; rw [smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ ξ, (𝓕⁻ f) ξ • G ξ := this.symm
    _ = ∫ ξ, g ξ • 𝓕⁻ f ξ := by
        congr 1; funext ξ; rw [hG, Complex.real_smul, smul_eq_mul, mul_comm]

/-- An integrable square-integrable function with integrable Fourier transform is bounded
almost everywhere by the `L¹` norm of its Fourier transform. -/
lemma ae_norm_le_integral_norm_fourier {f : E → ℂ} (h1 : Integrable f) (h2 : MemLp f 2)
    (hF : Integrable (𝓕 f)) : ∀ᵐ x, ‖f x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := by
  have hF2 : MemLp (𝓕 f) 2 :=
    (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E))).ae_eq
      (coeFn_fourier_toLp h1 h2)
  have hL : hF2.toLp (𝓕 f) = 𝓕 (h2.toLp f) :=
    Lp.ext (hF2.coeFn_toLp.trans (coeFn_fourier_toLp h1 h2).symm)
  have hinv := coeFn_fourierInv_toLp hF hF2
  rw [hL, fourierInv_fourier_eq] at hinv
  filter_upwards [hinv, h2.coeFn_toLp] with x hx hx'
  rw [← hx', hx, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-! ## B. A weighted Cauchy–Schwarz inequality -/

/-- If `W a²` and `W⁻¹` are integrable for a positive weight `W`, then `a` is integrable
and `(∫ a)² ≤ (∫ W a²) (∫ W⁻¹)`. -/
lemma integrable_and_sq_integral_le {a W : E → ℝ} (ha : ∀ ξ, 0 ≤ a ξ) (hW : ∀ ξ, 0 < W ξ)
    (ham : AEStronglyMeasurable a) (hA : Integrable fun ξ => W ξ * a ξ ^ 2)
    (hK : Integrable fun ξ => (W ξ)⁻¹) :
    Integrable a ∧ (∫ ξ, a ξ) ^ 2 ≤ (∫ ξ, W ξ * a ξ ^ 2) * ∫ ξ, (W ξ)⁻¹ := by
  have hpt : ∀ t, 0 < t → ∀ ξ, 2 * a ξ ≤ t * (W ξ * a ξ ^ 2) + (W ξ)⁻¹ / t := by
    intro t ht ξ
    have hw := hW ξ
    rw [← sub_nonneg]
    have : t * (W ξ * a ξ ^ 2) + (W ξ)⁻¹ / t - 2 * a ξ =
        (t * W ξ * a ξ - 1) ^ 2 / (t * W ξ) := by
      field_simp; ring
    rw [this]; positivity
  have hint : Integrable a := by
    refine ((hA.add hK).div_const 2).mono' ham (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha ξ)]
    have := hpt 1 one_pos ξ
    simp only [one_mul, div_one] at this
    show a ξ ≤ (W ξ * a ξ ^ 2 + (W ξ)⁻¹) / 2
    linarith
  refine ⟨hint, ?_⟩
  set S := ∫ ξ, a ξ
  set A := ∫ ξ, W ξ * a ξ ^ 2
  set K := ∫ ξ, (W ξ)⁻¹
  have hS : ∀ t, 0 < t → 2 * S ≤ t * A + K / t := fun t ht => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add (hA.const_mul t) (hK.div_const t)]
    exact integral_mono (hint.const_mul 2) ((hA.const_mul t).add (hK.div_const t)) (hpt t ht)
  have hA0 : 0 ≤ A := integral_nonneg fun ξ => mul_nonneg (hW ξ).le (sq_nonneg _)
  have hK0 : 0 ≤ K := integral_nonneg fun ξ => (inv_pos.2 (hW ξ)).le
  by_contra hlt
  push Not at hlt
  have hS0 : 0 < S := by
    have h0 : 0 ≤ S := integral_nonneg ha
    by_contra h; nlinarith [mul_nonneg hA0 hK0]
  rcases hA0.eq_or_lt with hA0 | hA0
  · have ht : 0 < K / S + 1 := by positivity
    have h1 := hS _ ht
    rw [← hA0, mul_zero, zero_add] at h1
    have h2 : K / (K / S + 1) < S := by
      rw [div_lt_iff₀ ht, mul_add, mul_div_cancel₀ _ hS0.ne', mul_one]; linarith
    linarith
  · have h1 := hS (S / A) (div_pos hS0 hA0)
    rw [div_mul_cancel₀ _ hA0.ne', div_div_eq_mul_div] at h1
    have h2 : K * A / S < S := by
      rw [div_lt_iff₀ hS0]; nlinarith
    linarith

/-! ## C. A local `L^∞` bound in low dimension -/

section Local

variable {u : E → ℝ} {g : E → E}

/-- If `(1 + ‖ξ‖²)⁻¹` is integrable, as in dimension one, an `H¹` function vanishing outside a
ball is essentially bounded by its `H¹` norm. -/
lemma HasWeakGrad.ae_sq_le (h : HasWeakGrad u g) {R : ℝ} (hu : ∀ x, R < ‖x‖ → u x = 0)
    (hg : ∀ x, R < ‖x‖ → g x = 0) (hK : Integrable fun ξ : E => (1 + ‖ξ‖ ^ 2)⁻¹) :
    ∀ᵐ x, u x ^ 2 ≤ (∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹) * ((∫ x, u x ^ 2) + ∫ x, ‖g x‖ ^ 2) := by
  set f : E → ℂ := fun x => (u x : ℂ)
  have hfu : ∀ x, ‖f x‖ ^ 2 = u x ^ 2 := fun x => by simp [f, Complex.norm_real, sq_abs]
  have h2 : MemLp f 2 := h.memLp.ofReal
  have h1 : Integrable f := integrable_of_memLp_two_of_vanishing (R := R) h2
    fun x hx => by simp [f, hu x hx]
  obtain ⟨hint, heq⟩ := h.integral_norm_sq_mul_fourier hu hg
  have hF2 := integrable_norm_sq_fourier h1 h2
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ h1
  have hA : Integrable fun ξ => (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 := by
    refine (hF2.add hint).congr (Eventually.of_forall fun ξ => ?_)
    show ‖𝓕 f ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2; ring
  obtain ⟨hFi, hCS⟩ := integrable_and_sq_integral_le (a := fun ξ => ‖𝓕 f ξ‖)
    (W := fun ξ => 1 + ‖ξ‖ ^ 2) (fun _ => norm_nonneg _) (fun _ => by positivity)
    hc.norm.aestronglyMeasurable hA hK
  have hAeq : ∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 =
      (∫ x, u x ^ 2) + (∫ x, ‖g x‖ ^ 2) / (2 * Real.pi) ^ 2 := by
    simp_rw [add_mul, one_mul]
    rw [integral_add hF2 hint, heq, integral_norm_sq_fourier h1 h2]
    simp_rw [hfu]
  have hg0 : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hK0 : 0 ≤ ∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹ := integral_nonneg fun _ => by positivity
  have hpi : (∫ x, ‖g x‖ ^ 2) / (2 * Real.pi) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 :=
    div_le_self hg0 (by nlinarith [Real.two_le_pi])
  filter_upwards [ae_norm_le_integral_norm_fourier h1 h2
    ((integrable_norm_iff hc.aestronglyMeasurable).1 hFi)] with x hx
  calc u x ^ 2 = ‖f x‖ ^ 2 := (hfu x).symm
    _ ≤ (∫ ξ, ‖𝓕 f ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ ≤ _ := hCS
    _ ≤ _ := by
      rw [hAeq, mul_comm]
      gcongr

/-- The unit cutoff centred at `y`. -/
def cutoffAt (y x : E) : ℝ := cutoff 1 (x - y)

omit [MeasurableSpace E] [BorelSpace E] in
lemma gradient_cutoffAt (y x : E) : ∇ (cutoffAt y) x = ∇ (cutoff 1) (x - y) := by
  unfold cutoffAt; simp only [gradient]; rw [fderiv_comp_sub]

/-- The local `L^∞` bound for any `u ∈ H¹`: on the unit ball around `y`, `u²` is bounded by
the `H¹` norm of `u` on the ball of radius two. -/
lemma HasWeakGrad.ae_sq_le_local (h : HasWeakGrad u g)
    (hK : Integrable fun ξ : E => (1 + ‖ξ‖ ^ 2)⁻¹) {L : ℝ}
    (hL : ∀ x : E, ‖∇ (ConcentrationCompactness.cutoff 1) x‖ ≤ L) (y : E) :
    ∀ᵐ x, x ∈ closedBall y 1 → u x ^ 2 ≤ (∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹) * (2 + 2 * L ^ 2) *
      ∫ x in closedBall y 2, (u x ^ 2 + ‖g x‖ ^ 2) := by
  set χ := cutoffAt (E := E) y
  have hχ : ContDiff ℝ ∞ χ := (contDiff_cutoff 1).comp (contDiff_id.sub contDiff_const)
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => cutoff_nonneg _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => cutoff_le_one _ _
  have hχ' : ∀ x, ‖∇ χ x‖ ≤ L := fun x => by rw [gradient_cutoffAt]; exact hL _
  have hloc := h.mul_left hχ (C := max 1 L)
    (fun x => by rw [abs_of_nonneg (hχ0 x)]; exact (hχ1 x).trans (le_max_left _ _))
    (fun x => (hχ' x).trans (le_max_right _ _))
  have hfar : ∀ x, ‖y‖ + 2 < ‖x‖ → 2 * 1 < ‖x - y‖ := fun x hx => by
    have := norm_sub_norm_le x y; linarith
  have hb := hloc.ae_sq_le (R := ‖y‖ + 2)
    (fun x hx => by
      simp only [χ, cutoffAt, cutoff_eq_zero one_pos (hfar x hx).le, zero_mul])
    (fun x hx => by
      simp only [χ, cutoffAt, cutoff_eq_zero one_pos (hfar x hx).le, gradient_cutoffAt,
        gradient_cutoff_eq_zero one_pos (hfar x hx), zero_smul, smul_zero, add_zero]) hK
  set c₀ : ℝ := 2 + 2 * L ^ 2
  have hgi : Integrable fun x => ‖g x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm h.memLp_grad.aestronglyMeasurable).1 h.memLp_grad
  have hhi : Integrable fun x => u x ^ 2 + ‖g x‖ ^ 2 := h.memLp.integrable_sq.add hgi
  have hpt : ∀ x, (χ x * u x) ^ 2 + ‖χ x • g x + u x • ∇ χ x‖ ^ 2 ≤
      (closedBall y 2).indicator (fun x => c₀ * (u x ^ 2 + ‖g x‖ ^ 2)) x := fun x => by
    by_cases hx : x ∈ closedBall y 2
    · rw [Set.indicator_of_mem hx]
      have e1 : (χ x * u x) ^ 2 ≤ u x ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 x) (hχ1 x))
      have e2 : ‖χ x • g x + u x • ∇ χ x‖ ≤ ‖g x‖ + |u x| * L := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
        · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hχ' x
      have e3 : ‖χ x • g x + u x • ∇ χ x‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * L ^ 2 * u x ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans ?_
        nlinarith [sq_nonneg (‖g x‖ - |u x| * L), sq_abs (u x)]
      have : 0 ≤ L ^ 2 * ‖g x‖ ^ 2 := by positivity
      nlinarith
    · rw [Set.indicator_of_notMem hx]
      have hx' : 2 * 1 < ‖x - y‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hx; linarith
      simp [χ, cutoffAt, cutoff_eq_zero one_pos hx'.le, gradient_cutoffAt,
        gradient_cutoff_eq_zero one_pos hx']
  have hloc2 : Integrable fun x => ‖χ x • g x + u x • ∇ χ x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hloc.memLp_grad.aestronglyMeasurable).1 hloc.memLp_grad
  have hI : (∫ x, (χ x * u x) ^ 2) + ∫ x, ‖χ x • g x + u x • ∇ χ x‖ ^ 2 ≤
      c₀ * ∫ x in closedBall y 2, (u x ^ 2 + ‖g x‖ ^ 2) := by
    rw [← integral_add hloc.memLp.integrable_sq hloc2, ← integral_const_mul,
      ← integral_indicator measurableSet_closedBall]
    exact integral_mono (hloc.memLp.integrable_sq.add hloc2)
      ((hhi.const_mul c₀).indicator measurableSet_closedBall) hpt
  have hK0 : 0 ≤ ∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹ := integral_nonneg fun _ => by positivity
  filter_upwards [hb] with x hx hxy
  have h1 : χ x = 1 := cutoff_eq_one one_pos (by
    rw [mem_closedBall, dist_eq_norm] at hxy; exact hxy)
  rw [h1, one_mul] at hx
  calc u x ^ 2 ≤ _ := hx
    _ ≤ (∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹) * (c₀ * ∫ x in closedBall y 2, (u x ^ 2 + ‖g x‖ ^ 2)) := by
      gcongr
    _ = _ := by ring

end Local

/-! ## D. Averaging over balls -/

omit [FiniteDimensional ℝ E] in
/-- Integrating the integrals over the balls `closedBall y r` in `y` gives the volume of the
ball times the integral. -/
lemma lintegral_lintegral_closedBall [FiniteDimensional ℝ E] (f : E → ℝ≥0∞)
    (hf : AEMeasurable f) (r : ℝ) :
    ∫⁻ y, ∫⁻ x in closedBall y r, f x = volume (closedBall (0 : E) r) * ∫⁻ x, f x := by
  have hm : MeasurableSet {p : E × E | dist p.2 p.1 ≤ r} :=
    measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const
  calc ∫⁻ y, ∫⁻ x in closedBall y r, f x
      = ∫⁻ y, ∫⁻ x, {p : E × E | dist p.2 p.1 ≤ r}.indicator (fun p => f p.2) (y, x) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun x => ?_
        simp only [Set.indicator, mem_closedBall, Set.mem_ofPred_eq]
    _ = ∫⁻ x, ∫⁻ y, {p : E × E | dist p.2 p.1 ≤ r}.indicator (fun p => f p.2) (y, x) :=
        lintegral_lintegral_swap ((hf.comp_snd).indicator hm)
    _ = ∫⁻ x, f x * volume (closedBall (0 : E) r) := by
        refine lintegral_congr fun x => ?_
        have : (fun y => {p : E × E | dist p.2 p.1 ≤ r}.indicator (fun p => f p.2) (y, x)) =
            (closedBall x r).indicator (fun _ => f x) := by
          ext y; simp only [Set.indicator, mem_closedBall, Set.mem_ofPred_eq, dist_comm]
        rw [this, lintegral_indicator_const measurableSet_closedBall,
          Measure.addHaar_closedBall_center, mul_comm]
    _ = _ := by rw [lintegral_mul_const' _ _ measure_closedBall_lt_top.ne, mul_comm]

/-! ## E. Lions' vanishing lemma -/

/-- **Lions' vanishing lemma** in low dimension (whenever `(1 + ‖ξ‖²)⁻¹` is integrable, as on
`ℝ`): there is a constant `C` such that every `u ∈ H¹` whose mass in each unit ball is at most
`ε` satisfies `∫ u⁴ ≤ C ε ‖u‖²_{H¹}`. -/
theorem exists_integral_pow_four_le (hK : Integrable fun ξ : E => (1 + ‖ξ‖ ^ 2)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ) (g : E → E), HasWeakGrad u g → ∀ ε : ℝ,
      (∀ y, ∫ x in closedBall y 1, u x ^ 2 ≤ ε) →
      Integrable (fun x => u x ^ 4) ∧
        ∫ x, u x ^ 4 ≤ C * ε * ((∫ x, u x ^ 2) + ∫ x, ‖g x‖ ^ 2) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradient_cutoff_le (E := E)
  have hL1 : ∀ x : E, ‖∇ (cutoff 1) x‖ ≤ L := fun x => by simpa using hL 1 one_pos x
  set K := ∫ ξ : E, (1 + ‖ξ‖ ^ 2)⁻¹
  have hK0 : 0 ≤ K := integral_nonneg fun _ => by positivity
  set c₀ : ℝ := 2 + 2 * L ^ 2
  set v₁ := volume (closedBall (0 : E) 1)
  set v₂ := volume (closedBall (0 : E) 2)
  have hv₁ : v₁ ≠ 0 := (measure_closedBall_pos volume (0 : E) one_pos).ne'
  have hv₁' : v₁ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hv₂' : v₂ ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨K * c₀ * v₂.toReal / v₁.toReal, by positivity, fun u g h ε hε => ?_⟩
  have hε0 : 0 ≤ ε := (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _).trans
    (hε 0)
  set H : E → ℝ := fun x => u x ^ 2 + ‖g x‖ ^ 2
  have hgi : Integrable fun x => ‖g x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm h.memLp_grad.aestronglyMeasurable).1 h.memLp_grad
  have hHi : Integrable H := h.memLp.integrable_sq.add hgi
  have hH0 : ∀ x, 0 ≤ H x := fun x => by positivity
  have hum : AEStronglyMeasurable fun x => u x ^ 4 := h.memLp.aestronglyMeasurable.pow 4
  set M : E → ℝ := fun y => K * c₀ * ∫ x in closedBall y 2, H x
  have hloc := fun y => h.ae_sq_le_local hK hL1 y
  -- the bound on each unit ball
  have hball : ∀ y, ∫⁻ x in closedBall y 1, ENNReal.ofReal (u x ^ 4) ≤
      ENNReal.ofReal (K * c₀) * (∫⁻ x in closedBall y 2, ENNReal.ofReal (H x)) *
        ENNReal.ofReal ε := fun y => by
    calc ∫⁻ x in closedBall y 1, ENNReal.ofReal (u x ^ 4)
        ≤ ∫⁻ x in closedBall y 1, ENNReal.ofReal (M y) * ENNReal.ofReal (u x ^ 2) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_closedBall).2 ?_)
          filter_upwards [hloc y] with x hx hxy
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hx hxy
          calc u x ^ 4 = u x ^ 2 * u x ^ 2 := by ring
            _ ≤ M y * u x ^ 2 := by gcongr
      _ = ENNReal.ofReal (M y) * ENNReal.ofReal (∫ x in closedBall y 1, u x ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal h.memLp.integrable_sq.integrableOn
              (Eventually.of_forall fun _ => sq_nonneg _)]
      _ ≤ ENNReal.ofReal (M y) * ENNReal.ofReal ε := by
          gcongr; exact hε y
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
            hHi.integrableOn (Eventually.of_forall hH0)]
  -- averaging over the centres
  have hX : v₁ * ∫⁻ x, ENNReal.ofReal (u x ^ 4) ≤
      ENNReal.ofReal (K * c₀) * (v₂ * ENNReal.ofReal (∫ x, H x)) * ENNReal.ofReal ε := by
    rw [← lintegral_lintegral_closedBall _ hum.aemeasurable.ennreal_ofReal]
    refine (lintegral_mono hball).trans_eq ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_closedBall _ hHi.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hHi (Eventually.of_forall hH0)]
  have hfin : ∫⁻ x, ENNReal.ofReal (u x ^ 4) < ⊤ := by
    have hlt : v₁ * ∫⁻ x, ENNReal.ofReal (u x ^ 4) < ⊤ := hX.trans_lt (by
      apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hv₂'.lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top)
    exact (ENNReal.mul_lt_top_iff.1 hlt).elim (fun h => h.2)
      (fun h => h.elim (fun h0 => absurd h0 hv₁) fun h0 => h0 ▸ ENNReal.zero_lt_top)
  have hint : Integrable fun x => u x ^ 4 :=
    ⟨hum, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)).2 hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    hum]
  have hX' : ∫⁻ x, ENNReal.ofReal (u x ^ 4) ≤
      ENNReal.ofReal (K * c₀) * (v₂ * ENNReal.ofReal (∫ x, H x)) * ENNReal.ofReal ε / v₁ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hv₁) (Or.inl hv₁'), mul_comm]; exact hX
  have hHint : ∫ x, H x = (∫ x, u x ^ 2) + ∫ x, ‖g x‖ ^ 2 :=
    integral_add h.memLp.integrable_sq hgi
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by finiteness) hv₁) hX').trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hε0,
    ENNReal.toReal_ofReal (integral_nonneg hH0), hHint]
  ring

/-- **Lions' vanishing lemma for sequences.** An `H¹`-bounded sequence whose mass in every
unit ball tends to zero uniformly tends to zero in `L⁴`. -/
theorem tendsto_integral_pow_four_of_vanishing
    (hK : Integrable fun ξ : E => (1 + ‖ξ‖ ^ 2)⁻¹) {u : ℕ → E → ℝ} {g : ℕ → E → E}
    (h : ∀ k, HasWeakGrad (u k) (g k)) {B : ℝ}
    (hB : ∀ k, (∫ x, u k x ^ 2) + ∫ x, ‖g k x‖ ^ 2 ≤ B) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hloc : ∀ k y, ∫ x in closedBall y 1, u k x ^ 2 ≤ ε k) :
    Tendsto (fun k => ∫ x, u k x ^ 4) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_pow_four_le hK
  have hε0 : ∀ k, 0 ≤ ε k := fun k =>
    (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _).trans (hloc k 0)
  have hlim : Tendsto (fun k => C * ε k * B) atTop (𝓝 0) := by
    simpa using (hε.const_mul C).mul_const B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => integral_nonneg fun x => by positivity) fun k => ?_
  exact (hC _ _ (h k) _ (hloc k)).2.trans
    (mul_le_mul_of_nonneg_left (hB k) (mul_nonneg hC0 (hε0 k)))

end ConcentrationCompactness
