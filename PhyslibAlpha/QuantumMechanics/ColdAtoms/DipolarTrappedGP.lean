/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarRotatingGP
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fast spin rotation in a spatial trap

The nonlinear averaging limit persists in a finite-depth spatial potential.

## i. Overview

The external potential acts by convolution in momentum and pointwise multiplication in space.
Any potential with integrable Fourier amplitude is admissible. In particular, Schwartz wells
can be specified directly in position space. The drive and the average see the same potential.

## ii. Key results

- `trapped_spinor_limit` gives a common existence interval and convergence in the Wiener norm.
- `schwartz_potential` constructs the physical-space multiplication operator for a Schwartz trap.

## iii. Table of contents

- A. Spatial potential
- B. Trapped nonlinear evolution

## iv. References

- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://arxiv.org/abs/1906.06115
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarTrappedGP

open DipolarEuclidean DipolarFastRotation DipolarRotatingGP MeasureTheory
open scoped FourierTransform SchwartzMap Topology NNReal

/-! ## A. Spatial potential -/

/-- Spatial potential contribution to the Schrödinger time derivative. -/
def potential (v : Amplitude) (a : State) : State := fun i => (-Complex.I) • convolve v (a i)

private lemma scalar_lipschitz (v : Amplitude) :
    LipschitzWith ‖v‖₊ (fun x => (-Complex.I) • convolve v x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← smul_sub, ← convolve_sub_right, norm_smul, dist_eq_norm]
  simpa using norm_convolution_le v (x - y)

private lemma potential_lipschitz (v : Amplitude) : LipschitzWith ‖v‖₊ (potential v) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  exact dist_pi_le_iff'.mpr fun i => ((scalar_lipschitz v).dist_le_mul (a i) (b i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b i) (norm_nonneg v))

private lemma potential_zero (v : Amplitude) : potential v 0 = 0 := by
  funext i
  have h : convolve v 0 = 0 := norm_le_zero_iff.mp ((norm_convolution_le v 0).trans (by simp))
  simp [potential, h]

/-- The Fourier amplitude of a spatial Schwartz trap, with mathlib's Fourier convention. -/
def trapAmplitude (U : 𝓢(Wave, ℂ)) : Amplitude := (𝓕 U).integrable.toL1 _

/-- Inverse Fourier reconstruction recovers multiplication by the specified spatial trap. -/
lemma schwartz_potential (U : 𝓢(Wave, ℂ)) (a : Amplitude) (x : Wave) :
    𝓕⁻ (convolve (trapAmplitude U) a : Wave → ℂ) x = U x * 𝓕⁻ (a : Wave → ℂ) x := by
  have he : (trapAmplitude U : Wave → ℂ) =ᵐ[volume] (𝓕 U : 𝓢(Wave, ℂ)) :=
    Integrable.coeFn_toL1 _
  rw [inverse_convolve, Real.fourierInv_congr_ae he x, ← SchwartzMap.fourierInv_coe]
  simp

/-! ## B. Trapped nonlinear evolution -/

/-- Trap in the kinetic interaction picture, retaining its spatial dependence. -/
def trappedField (κ : ℝ) (v : Amplitude) (t : ℝ) (a : State) : State :=
  evolve κ (-t) (potential v (evolve κ t a))

private lemma trapped_continuous (κ : ℝ) (v : Amplitude) {w : ℝ → State} (hw : Continuous w) :
    Continuous (fun t => trappedField κ v t (w t)) :=
  (evolve_continuous κ).comp (continuous_neg.prodMk ((potential_lipschitz v).continuous.comp
    ((evolve_continuous κ).comp (continuous_id.prodMk hw))))

private lemma trapped_lipschitz (κ : ℝ) (v : Amplitude) (t : ℝ) :
    LipschitzWith ‖v‖₊ (trappedField κ v t) :=
  ((evolve_isometry κ (-t)).lipschitzWith.comp
    ((potential_lipschitz v).comp (evolve_isometry κ t).lipschitzWith)).weaken (by simp)

/-- Driven and secular solutions in the prescribed trap are unique among continuous
mild solutions, independently of the frequency. -/
lemma trapped_unique (κ g₀ g₁ c : ℝ) (v : Amplitude) {a : State} {drive : Option ℝ}
    {T : ℝ} (hT : 0 ≤ T) {u w : ℝ → State}
    (hu : IsTrappedSolution (trappedField κ v) κ (channels g₀ g₁ c) frequency drive a T u)
    (hw : IsTrappedSolution (trappedField κ v) κ (channels g₀ g₁ c) frequency drive a T w) :
    Set.EqOn u w (Set.Icc 0 T) :=
  trapped_solution_unique (trapped_lipschitz κ v) (trapped_continuous κ v) hu hw hT

/-- Three-dimensional rotating spin-one solutions in a trap converge on a common interval
to the trapped secular solution, for every integrable spinor and trap Fourier amplitude. -/
lemma trapped_spinor_limit (κ g₀ g₁ c : ℝ) (v : Amplitude) (a : State) :
    let m := channels g₀ g₁ c
    ∃ T > 0, ∃ (u : ℝ → State) (w : ℝ → ℝ → State),
      IsTrappedSolution (trappedField κ v) κ m frequency none a T u ∧
      (∀ ω, IsTrappedSolution (trappedField κ v) κ m frequency (some ω) a T (w ω)) ∧
      TendstoUniformlyOn w u Filter.atTop (Set.Icc 0 T) := by
  apply exists_trapped_average (B := ‖v‖₊)
  · exact trapped_continuous κ v
  · exact trapped_lipschitz κ v
  · intro t
    have hz (s : ℝ) : evolve κ s 0 = 0 := by ext i; simp [evolve]
    simp [trappedField, hz, potential_zero]

end ColdAtoms.DipolarTrappedGP
