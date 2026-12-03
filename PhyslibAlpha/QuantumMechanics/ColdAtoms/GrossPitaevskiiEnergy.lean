/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiSobolev
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conservation of energy for the dipolar Gross–Pitaevskii equation

The Gross–Pitaevskii energy `E(u) = ‖∇u‖² + ½ ∫ (V * |u|²) |u|²` is conserved along `Hˢ`
solutions with enough regularity.

## i. Overview

In Fourier variables, with `f = û` and `k = (|u|²)^`, the energy reads
`E = ∫ 4π² |ξ|² |f|² dξ + ½ ∫ m |k|² dη`, where `m = V̂` is the bounded, even and real Fourier
transform of the interaction (contact and dipolar). We define it on `Hᵗ` profiles with `t ≥ 1`
and `2t > d`, where it is a differentiable function. A solution in `Hˢ` with `s ≥ t + 2`
is differentiable in time as a curve in `Hᵗ`, with derivative `-i (4π² |ξ|² f + (m k) ⋆ f)`.

The derivative of the energy in the direction `δ` is `2 Re ∫ conj(4π² |ξ|² f + (m k) ⋆ f) δ`.
The kinetic part is immediate, and the interaction part follows from Fubini's theorem and the
symmetry `k(-η) = conj k(η)` together with the evenness of `m`. In the direction of the flow
`δ = -i (4π² |ξ|² f + (m k) ⋆ f)` this vanishes, and the abstract conservation law
`SemilinearEvolution.IsMildOn.energy_eq` gives `E(u(t)) = E(u(0))`.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiEnergy.hasFDerivAt_energy` : the energy is differentiable on `Hᵗ`.
- `ColdAtoms.GrossPitaevskiiEnergy.energy_eq` : conservation of energy.

## iii. Table of contents

- A. The energy on `Hᵗ` profiles
- B. The time derivative of a solution in `Hᵗ`
- C. The Hamiltonian identity
- D. Conservation of energy

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Theorem 4.10.1 and Section 6.1.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiEnergy

open MeasureTheory Set Metric Sobolev GrossPitaevskiiSobolev
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## A. The energy on `Hᵗ` profiles -/

/-- An energy index: a Sobolev exponent `t ≥ 1` with `2t > d`. -/
structure EnergyIndex (d : ℕ) extends Index d where
  /-- The kinetic energy is finite. -/
  one_le : 1 ≤ s

variable (τ : EnergyIndex d) (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

lemma dispersion_le (ξ : EuclideanSpace ℝ (Fin d)) :
    dispersion ξ ≤ (2 * Real.pi) ^ 2 * weight τ.s ξ ^ 2 := by
  have h₁ : ‖ξ‖ ≤ weight τ.s ξ :=
    (le_add_of_nonneg_left zero_le_one).trans
      (Real.self_le_rpow_of_one_le (by linarith [norm_nonneg ξ]) τ.one_le)
  unfold dispersion
  gcongr

/-- The kinetic weight `4π² |ξ|² / w(ξ)²` on profiles. -/
def kineticWeight (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((dispersion ξ / weight τ.s ξ ^ 2 : ℝ) : ℂ)

lemma memLp_kineticWeight : MemLp (kineticWeight τ) ⊤ volume := by
  refine memLp_top_of_bound ?_ ((2 * Real.pi) ^ 2) (ae_of_all _ fun ξ => ?_)
  · exact (Complex.measurable_ofReal.comp ((measurable_dispersion).div
      ((measurable_weight τ.s).pow_const 2))).aestronglyMeasurable
  · have hw := weight_pos τ.s ξ
    rw [kineticWeight, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by unfold dispersion; positivity) (by positivity)), div_le_iff₀ (by positivity)]
    exact dispersion_le τ ξ

/-- The kinetic operator on profiles. -/
def kinetic : Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_kineticWeight τ)).restrictScalars ℝ

/-- The real-bilinear profile product. -/
def productR : Profile d →L[ℝ] Profile d →L[ℝ] Profile d :=
  (productCLM τ.toIndex).bilinearRestrictScalars ℝ

/-- The Fourier transform `k` of the density `|u|²` of a profile. -/
def densityMap (G : Profile d) : Profile d :=
  unweight τ.toIndex (productLp τ.toIndex G (reflect d G))

/-- The derivative of the density map. -/
def densityDeriv (G : Profile d) : Profile d →L[ℝ] Profile d :=
  ((unweight τ.toIndex).restrictScalars ℝ).comp
    ((productR τ).precompR (Profile d) G (reflect d) +
      (productR τ).precompL (Profile d) (ContinuousLinearMap.id ℝ (Profile d)) (reflect d G))

lemma hasFDerivAt_densityMap (G : Profile d) :
    HasFDerivAt (densityMap τ) (densityDeriv τ G) G :=
  ((unweight τ.toIndex).restrictScalars ℝ).hasFDerivAt.comp G
    ((productR τ).hasFDerivAt_of_bilinear (hasFDerivAt_id G) (reflect d).hasFDerivAt)

/-- The interaction operator on Fourier transforms of densities. -/
def interaction : Profile d →L[ℝ] Profile d := (multiplier m).restrictScalars ℝ

/-- The Gross–Pitaevskii energy `∫ 4π²|ξ|²|f|² + ½ ∫ m |k|²` of an `Hᵗ` profile. -/
def energy (G : Profile d) : ℝ :=
  inner ℝ G (kinetic τ G) + 1 / 2 * inner ℝ (densityMap τ G) (interaction m (densityMap τ G))

/-- The derivative of the energy. -/
def energyDeriv (G : Profile d) : Profile d →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (G, kinetic τ G)).comp ((ContinuousLinearMap.id ℝ _).prod (kinetic τ)) +
    (1 / 2 : ℝ) • (fderivInnerCLM ℝ (densityMap τ G, interaction m (densityMap τ G))).comp
      ((densityDeriv τ G).prod ((interaction m).comp (densityDeriv τ G)))

/-- The energy is differentiable on `Hᵗ` profiles. -/
lemma hasFDerivAt_energy (G : Profile d) :
    HasFDerivAt (energy τ m) (energyDeriv τ m G) G :=
  ((hasFDerivAt_id G).inner ℝ (kinetic τ).hasFDerivAt).add
    (((hasFDerivAt_densityMap τ G).inner ℝ
      ((interaction m).hasFDerivAt.comp G (hasFDerivAt_densityMap τ G))).const_mul (1 / 2))

lemma energyDeriv_apply (G h : Profile d) :
    energyDeriv τ m G h = inner ℝ G (kinetic τ h) + inner ℝ h (kinetic τ G) +
      1 / 2 * (inner ℝ (densityMap τ G) (interaction m (densityDeriv τ G h)) +
        inner ℝ (densityDeriv τ G h) (interaction m (densityMap τ G))) := by
  simp [energyDeriv]

end ColdAtoms.GrossPitaevskiiEnergy
