/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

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
equation and the insertion of the correlation profile into the pair term are inputs.

## ii. Key results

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
