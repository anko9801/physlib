/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.AnalyticEvolution
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scattering coefficient in Gross–Pitaevskii scaling

Short-range scattering correlations replace the bare interaction integral by the scattering length.

## i. Overview

In units where the one-particle kinetic operator is `-Δ`, an (s)-wave zero-energy
scattering solution has reduced radial function `u(r) = r f(r)`. For a central potential
of range `R`, the radial equation inside the range is `u'' = V u / 2` with `u(0) = 0`.
Outside the range the normalization `u(r) = r - a` defines the scattering length `a`.
Integration of a radial flux identity gives the three-dimensional integral of `V f`
as `8πa`.

The convolution by the correlation-weighted kernel `N³ (V f)(N x)` tends to multiplication
by that mass for a bounded continuous density. The same argument gives the
cubic Gross–Pitaevskii interaction for a bounded continuous condensate amplitude. The radial
solution is constructed for continuous repulsive potentials. Inserting its correlation profile
into the many-body collision still requires a dynamical estimate.

## ii. Key results

- `existsUnique_scatteringLength` constructs the wave and fixes its scattering length.
- `integral_radialKernel` identifies the coupling from the radial scattering equation.
- `tendsto_collision` gives the local limit of a concentrated interaction kernel.
- `tendsto_cubicInteraction` identifies the cubic coupling for the scattering-dressed kernel.

## iii. Table of contents

- A. The radial scattering identity
- B. The local nonlinear limit

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, *Derivation of the Gross-Pitaevskii equation for the
  dynamics of Bose-Einstein condensate*, Ann. of Math. 172, 291–370 (2010),
  https://annals.math.princeton.edu/2010/172-1/p06.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiScaling

open MeasureTheory Set Filter
open scoped Topology

/-- The three-dimensional relative coordinate of two atoms. -/
abbrev Position := EuclideanSpace ℝ (Fin 3)

/-!
## A. The radial scattering identity
-/

/-- Radial data for a regular zero-energy (s)-wave, matched to `r - a` at the edge. -/
structure RadialSolution (V u : ℝ → ℝ) (R a : ℝ) : Prop where
  /-- Radius of the potential support. -/
  range_pos : 0 < R
  /-- First radial derivative. -/
  differentiable : Differentiable ℝ u
  /-- The reduced scattering wave function vanishes at the origin. -/
  origin : u 0 = 0
  /-- Matching to the normalized exterior radial solution. -/
  match_value : u R = R - a
  /-- Matching the slope of the exterior radial solution. -/
  match_slope : deriv u R = 1
  /-- The zero-energy radial Schroedinger equation in relative coordinates. -/
  equation : ∀ r ∈ Icc 0 R, HasDerivAt (deriv u) (V r * u r / 2) r
  /-- The flux derivative is integrable over the interaction range. -/
  flux_integrable : IntervalIntegrable (fun r => r * (V r * u r / 2)) volume 0 R

/-- The short-distance pair interaction multiplied by the scattering correlation profile. -/
def radialKernel (V u : ℝ → ℝ) (R : ℝ) (x : Position) : ℝ :=
  (Ioo 0 R).indicator (fun r => V r * (u r / r)) ‖x‖

private def radialSystem (V : ℝ → ℝ) (r : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((V r / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma primitive_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun z => ∫ s in 0..z, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The regular solution shooting out from the origin with unit initial slope. -/
private lemma regular_wave {V : ℝ → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u d : ℝ → ℝ, u 0 = 0 ∧ d 0 = 1 ∧ Continuous d ∧
      (∀ t, HasDerivAt u (d t) t) ∧
      ∀ t ∈ Icc 0 R, HasDerivAt d (V t * u t / 2) t := by
  let A := radialSystem V
  have hA : Continuous A := by
    have he (t) : A t = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 +
        (V t / 2) • (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      ext <;> simp [A, radialSystem]
    simp_rw [show A = _ from funext he]
    fun_prop
  obtain ⟨w, hw, he⟩ := AnalyticEvolution.exists_integral_path hR A hA (0, 1)
  let F := fun t => A t (w t)
  have hF : Continuous F := hA.clm_apply hw
  let y := fun t => ((0, 1) : ℝ × ℝ) + ∫ s in 0..t, F s
  have hy (t) : HasDerivAt y (F t) t := (primitive_deriv hF t).const_add _
  have hw' (t) (ht : t ∈ Icc 0 R) : w t = y t := he t ht
  have h₁ (t) : HasDerivAt (fun r => (y r).1) (F t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy t)
  have h₂ (t) : HasDerivAt (fun r => (y r).2) (F t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy t)
  let d := fun t => (y t).2
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t => (h₂ t).continuousAt
  let u := fun t => ∫ s in 0..t, d s
  have hu (t) : HasDerivAt u (d t) t := primitive_deriv hd t
  have hu' (t) (ht : t ∈ Icc 0 R) : u t = (y t).1 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun z => (y z).1) (f' := d) (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        have hs' : s ∈ Icc 0 R := ⟨hs.1, hs.2.trans ht.2⟩
        exact (h₁ s).congr_deriv (congrArg Prod.snd (hw' s hs'))) (hd.intervalIntegrable ..)
    simpa [u, y] using hh
  refine ⟨u, d, by simp [u], by simp [d, y], hd, hu, fun t ht => ?_⟩
  apply (h₂ t).congr_deriv
  change V t / 2 * (w t).1 = V t * u t / 2
  rw [hw' t ht, hu' t ht]
  ring

/-- For a regular repulsive wave, the square of its slope is at least its initial value.
Indeed the derivatives of both the product of value and slope and the squared slope
are nonnegative in this order. -/
private lemma regular_slope_sq {V u d : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ t ∈ Icc 0 R, 0 ≤ V t) (h₀ : u 0 = 0) (hd₀ : d 0 = 1)
    (hu : ∀ t, HasDerivAt u (d t) t) (hd : ∀ t ∈ Icc 0 R, HasDerivAt d (V t * u t / 2) t) :
    ∀ t ∈ Icc 0 R, 1 ≤ d t ^ 2 := by
  have hz : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
  have hprod : MonotoneOn (fun t => u t * d t) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t ht => ((hu t).mul (hd t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => ((hu t).mul (hd t (interior_subset ht))).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (u * d) t
      rw [((hu t).mul (hd t (interior_subset ht))).deriv]
      nlinarith [mul_nonneg (hV t (interior_subset ht)) (sq_nonneg (u t)), sq_nonneg (d t)]
  have hsq : MonotoneOn (fun t => d t ^ 2) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t ht => ((hd t ht).pow 2).continuousAt.continuousWithinAt
    · exact fun t ht => ((hd t (interior_subset ht)).pow 2).differentiableAt.differentiableWithinAt
    · intro t ht
      have hp := hprod hz (interior_subset ht) (interior_subset ht).1
      simp only [h₀, zero_mul] at hp
      change 0 ≤ deriv (d ^ 2) t
      rw [((hd t (interior_subset ht)).pow 2).deriv]
      norm_num
      nlinarith [mul_nonneg (hV t (interior_subset ht)) hp]
  intro t ht
  simpa only [hd₀, one_pow] using hsq hz ht ht.1

/-- Every continuous repulsive radial potential on a ball admits a regular wave
matched to a unit exterior slope. The intercept defines its scattering length. -/
lemma exists_radialSolution {V : ℝ → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 < R)
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ V t) : ∃ a u, RadialSolution V u R a := by
  obtain ⟨u, d, hu₀, hd₀, _, hu, hd⟩ := regular_wave hV hR.le
  have hsq := regular_slope_sq hR.le hn hu₀ hd₀ hu hd R ⟨hR.le, le_rfl⟩
  have hne : d R ≠ 0 := by intro h; norm_num [h] at hsq
  let v := fun t => u t / d R
  have hv (t) : HasDerivAt v (d t / d R) t := (hu t).div_const _
  have hdv : deriv v = fun t => d t / d R := funext fun t => (hv t).deriv
  refine ⟨R - v R, v, hR, fun t => (hv t).differentiableAt, by simp [v, hu₀],
    by ring, by simp [hdv, hne], fun t ht => ?_, ?_⟩
  · rw [hdv]
    exact ((hd t ht).div_const _).congr_deriv (by dsimp [v]; ring)
  · have hc := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
    exact (continuous_id.mul ((hV.mul hc).div_const 2)).intervalIntegrable ..

/-- The radial Wronskian vanishes at the origin and is constant throughout the range.
Matching the exterior slope therefore fixes the scattering length uniquely. -/
lemma RadialSolution.scatteringLength_eq {V u v : ℝ → ℝ} {R a b : ℝ}
    (hu : RadialSolution V u R a) (hv : RadialSolution V v R b) : a = b := by
  let W := fun t => u t * deriv v t - deriv u t * v t
  have hd (t) (ht : t ∈ uIcc 0 R) : HasDerivAt W 0 t := by
    rw [uIcc_of_le hu.range_pos.le] at ht
    exact (((hu.differentiable t).hasDerivAt.mul (hv.equation t ht)).sub
      ((hu.equation t ht).mul (hv.differentiable t).hasDerivAt)).congr_deriv (by ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp [W, hu.origin, hv.origin, hu.match_value, hv.match_value, hu.match_slope,
    hv.match_slope] at he
  linarith

/-- Existence and uniqueness of the scattering length from the repulsive potential alone. -/
lemma existsUnique_scatteringLength {V : ℝ → ℝ} (hV : Continuous V) {R : ℝ} (hR : 0 < R)
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ V t) : ∃! a, ∃ u, RadialSolution V u R a := by
  obtain ⟨a, u, hu⟩ := exists_radialSolution hV hR hn
  exact ⟨a, ⟨u, hu⟩, fun b ⟨v, hv⟩ => hv.scatteringLength_eq hu⟩

/-- Compressing the potential by the GP scaling divides both its range and its scattering
length by the scale. The wave rescales with the same exterior slope. -/
lemma RadialSolution.rescale {V u : ℝ → ℝ} {R a k : ℝ} (h : RadialSolution V u R a)
    (hV : Continuous V) (hk : 0 < k) :
    RadialSolution (fun r => k ^ 2 * V (k * r)) (fun r => u (k * r) / k) (R / k) (a / k) := by
  let v := fun r => u (k * r) / k
  have hd (t) : HasDerivAt v (deriv u (k * t)) t := by
    apply (((h.differentiable _).hasDerivAt.comp t ((hasDerivAt_id t).const_mul k)
      ).div_const k).congr_deriv
    simp [hk.ne']
  have he : deriv v = fun t => deriv u (k * t) := funext fun t => (hd t).deriv
  have hR : k * (R / k) = R := by field_simp
  refine ⟨div_pos h.range_pos hk, fun t => (hd t).differentiableAt, by simp [h.origin],
    by rw [hR, h.match_value, sub_div], ?_, ?_, ?_⟩
  · change deriv v (R / k) = 1
    simpa only [he, hR] using h.match_slope
  · intro t ht
    change HasDerivAt (deriv v) _ t
    rw [he]
    have ht' : k * t ∈ Icc 0 R := ⟨mul_nonneg hk.le ht.1,
      (mul_comm k t).trans_le ((le_div_iff₀ hk).mp ht.2)⟩
    apply ((h.equation _ ht').comp t ((hasDerivAt_id t).const_mul k)).congr_deriv
    field_simp
  · apply Continuous.intervalIntegrable
    have hu := h.differentiable.continuous
    fun_prop

/-- Integrating the derivative of `r u' - u` gives the scattering length. -/
lemma radial_flux {V u : ℝ → ℝ} {R a : ℝ} (h : RadialSolution V u R a) :
    ∫ r in 0..R, r * (V r * u r / 2) = a := by
  have hd (r : ℝ) (hr : r ∈ uIcc 0 R) :
      HasDerivAt (fun s => s * deriv u s - u s) (r * (V r * u r / 2)) r := by
    rw [uIcc_of_le h.range_pos.le] at hr
    convert ((hasDerivAt_id r).mul (h.equation r hr)).sub
      (h.differentiable r).hasDerivAt using 1
    · funext s
      simp [mul_comm]
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h.flux_integrable,
    h.match_slope, h.match_value, h.origin]
  ring

private lemma radial_weight (V u : ℝ → ℝ) (R : ℝ) :
    EqOn (fun r => r ^ 2 * (Ioo 0 R).indicator (fun s => V s * (u s / s)) r)
      ((Ioo 0 R).indicator (fun r => 2 * (r * (V r * u r / 2)))) (Ioi 0) := by
  intro r hr
  by_cases hc : r ∈ Ioo 0 R
  · simp only [indicator_of_mem hc]
    field_simp [(mem_Ioi.mp hr).ne']
  · simp [indicator_of_notMem hc]

/-- A finite radial flux integral makes the three-dimensional correlation kernel integrable. -/
lemma integrable_radialKernel {V u : ℝ → ℝ} {R a : ℝ} (h : RadialSolution V u R a) :
    Integrable (radialKernel V u R) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.range_pos.le).1
    h.flux_integrable
  unfold radialKernel
  rw [integrable_fun_norm_addHaar (volume : Measure Position)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, show 3 - 1 = 2 by decide, smul_eq_mul]
  rw [integrableOn_congr_fun (radial_weight V u R) measurableSet_Ioi, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 R ⊆ Ioi 0 from fun _ hr => hr.1), restrict_Ioo_eq_restrict_Ioc]
  exact hi.const_mul 2

/-- The integral of the scattering-weighted interaction is `8π a`. -/
lemma integral_radialKernel {V u : ℝ → ℝ} {R a : ℝ} (h : RadialSolution V u R a) :
    ∫ x : Position, radialKernel V u R x = 8 * Real.pi * a := by
  classical
  have hr : ∫ r in Ioi (0 : ℝ),
      r ^ 2 * (Ioo 0 R).indicator (fun s => V s * (u s / s)) r =
      2 * ∫ r in (0 : ℝ)..R, r * (V r * u r / 2) := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Ioo 0 R).indicator (fun r => 2 * (r * (V r * u r / 2))) r := by
        exact setIntegral_congr_fun measurableSet_Ioi (radial_weight V u R)
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (show Ioo 0 R ⊆ Ioi 0 from fun _ hr => hr.1),
          integral_const_mul, intervalIntegral.integral_of_le h.range_pos.le,
          restrict_Ioo_eq_restrict_Ioc]
  have hv : (volume : Measure Position).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp (disch := positivity) [mul_comm]
  unfold radialKernel
  rw [integral_fun_norm_addHaar (volume : Measure Position)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, show 3 - 1 = 2 by decide, nsmul_eq_mul,
    smul_eq_mul]
  rw [hv, hr, radial_flux h]
  ring

/-!
## B. The local nonlinear limit
-/

/-- Pair collision term for a squeezed kernel, with `N = n + 1` to keep the scale positive. -/
def collision (W density : Position → ℝ) (x : Position) (n : ℕ) : ℝ :=
  ∫ y, ((n : ℝ) + 1) ^ 3 * W (((n : ℝ) + 1) • y) * density (x - y)

/-- Changing variables moves the large parameter from the interaction to the sampled density. -/
lemma collision_eq (W density : Position → ℝ) (x : Position) (n : ℕ) :
    collision W density x n = ∫ y, W y * density (x - (((n : ℝ) + 1)⁻¹) • y) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let f := fun y : Position => W y * density (x - N⁻¹ • y)
  have h := Measure.integral_comp_smul (volume : Measure Position) f N
  have hpos : 0 ≤ (N ^ 3)⁻¹ := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin, abs_of_nonneg hpos, smul_eq_mul] at h
  unfold collision
  change (∫ y : Position, N ^ 3 * W (N • y) * density (x - y)) = ∫ y, f y
  calc
    _ = N ^ 3 * ∫ y, f (N • y) := by
      rw [← integral_const_mul]
      congr with y
      simp [f, smul_smul, inv_mul_cancel₀ hN.ne', mul_assoc]
    _ = _ := by rw [h]; field_simp

/-- Concentrating an integrable interaction yields its mass times the local density. -/
lemma tendsto_collision {W density : Position → ℝ} {x : Position} {B : ℝ}
    (hW : Integrable W) (hρ : Continuous density) (hB : ∀ y, ‖density y‖ ≤ B) :
    Tendsto (collision W density x) atTop (𝓝 ((∫ y, W y) * density x)) := by
  rw [show collision W density x = fun n : ℕ => ∫ y,
    W y * density (x - (((n : ℝ) + 1)⁻¹) • y) from funext (collision_eq W density x)]
  rw [← integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖W y‖ * B)
  · exact Eventually.of_forall fun n => hW.aestronglyMeasurable.mul (by fun_prop)
  · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
      rw [norm_mul]
      gcongr
      exact hB _
  · exact hW.norm.mul_const B
  · apply Eventually.of_forall
    intro y
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hsmall := (tendsto_inv_atTop_zero.comp hn).smul_const y
    have hpoint : Tendsto (fun n : ℕ => x - ((n : ℝ) + 1)⁻¹ • y) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub hsmall
    exact ((hρ.tendsto x).comp hpoint).const_mul _

/-- The correlation-dressed cubic term converges with Gross–Pitaevskii coupling `8πa`. -/
lemma tendsto_cubicInteraction {V u : ℝ → ℝ} {R a B : ℝ} (h : RadialSolution V u R a)
    {ψ : Position → ℂ} (hψ : Continuous ψ)
    (hB : ∀ y, ‖Complex.normSq (ψ y)‖ ≤ B) (x : Position) :
    Tendsto (fun n => Complex.ofReal (collision (radialKernel V u R)
      (fun y => Complex.normSq (ψ y)) x n) * ψ x) atTop
      (𝓝 (Complex.ofReal (8 * Real.pi * a * Complex.normSq (ψ x)) * ψ x)) := by
  have hc := tendsto_collision (integrable_radialKernel h)
    (Complex.continuous_normSq.comp hψ) hB (x := x)
  rw [integral_radialKernel h] at hc
  exact ((Complex.continuous_ofReal.tendsto _).comp hc).mul_const _

end ColdAtoms.GrossPitaevskiiScaling
