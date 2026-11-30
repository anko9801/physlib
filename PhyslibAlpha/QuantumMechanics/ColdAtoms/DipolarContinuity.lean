/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpinor
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskii
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Mathlib.Tactic.Ring
/-!
# Local particle conservation in a continuum dipolar spinor gas

The full dipolar spin coupling cancels from the particle continuity equation in three dimensions.

## i. Overview

The spin density sources a real nonlocal field through an integral over three-dimensional
space. We omit a ball of positive radius around the singularity of the dipolar kernel and
require integrability of the resulting field. Each spin amplitude obeys the Gross–Pitaevskii
equation with its kinetic Laplacian, the dipolar spin operator and a real scalar potential.
Using Hermiticity and the spatial product rule, we derive the total local continuity equation.
The result applies at fixed cutoff to classical solutions with twice differentiable spatial
profiles and continuously differentiable spatial derivatives.

## ii. Key results

- `div_current` relates a component's current divergence to its complex Laplacian.
- `IsSolutionAt.continuity` expresses the total density loss as the sum of the outward fluxes.

## iii. Table of contents

- A. Dipolar convolution and evolution
- B. The spatial current and local number balance

## iv. References

- M. O. Borgh, J. Lovegrove and J. Ruostekoski, *Internal structure and stability of vortices in
  a dipolar spinor Bose–Einstein condensate*, Eqs. (3)–(6) and Appendix A.
  https://eprints.soton.ac.uk/407674/1/dipolar_structure_pra_final.pdf
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarContinuity

open DipolarSpinor DipolarTensor Matrix Complex MeasureTheory
open scoped ComplexConjugate

variable {σ : Type*} [Fintype σ]

/-!
## A. Dipolar convolution and evolution
-/

/-- Real-space interaction tensor `c (I − 3 r̂ r̂ᵀ)/r³` outside a spherical exclusion radius. -/
def cutoffKernel (radius : {r : ℝ // 0 < r}) (c : ℝ) (r : Space 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if radius.val < ‖r‖ then tensor (-c / ‖r‖ ^ 3) (fun i => r i / ‖r‖) else 0

/-- Contribution of the spin density at `y` to the dipolar field at `x`. The real coefficient
includes the coupling divided by `ℏ`; the resulting field is in angular-frequency units. -/
def fieldIntegrand (radius : {r : ℝ // 0 < r}) (c : ℝ) (J : Fin 3 → Matrix σ σ ℂ)
    (φ : Space 3 → σ → ℂ) (x y : Space 3) : Cartesian :=
  cutoffKernel radius c (x - y) *ᵥ spinDensity J (fun p => φ p.2 p.1) y

/-- The real-space integral of the dipolar field in all three components. -/
def dipolarField (radius : {r : ℝ // 0 < r}) (c : ℝ) (J : Fin 3 → Matrix σ σ ℂ)
    (φ : Space 3 → σ → ℂ) (x : Space 3) : Cartesian :=
  ∫ y, fieldIntegrand radius c J φ x y

/-- The complex Laplacian assembled from Physlib's three-dimensional scalar Laplacians. -/
def complexLaplacian (φ : Space 3 → ℂ) (x : Space 3) : ℂ :=
  ⟨Space.laplacian (fun y => (φ y).re) x, Space.laplacian (fun y => (φ y).im) x⟩

/-- Classical dipolar spinor GP evolution at one spacetime point. `V` is a real scalar
angular frequency, which may include a local trap or spin-independent contact mean field. -/
structure IsSolutionAt (mass radius : {r : ℝ // 0 < r}) (c : ℝ)
    (J : Fin 3 → Matrix σ σ ℂ) (V : ℝ) (ψ : ℝ → Space 3 → σ → ℂ) (t : ℝ) (x : Space 3) : Prop where
  /-- The spin components represent observables. -/
  hermitian : ∀ a, (J a).IsHermitian
  /-- The cut-off spatial convolution exists as a Bochner integral. -/
  field_integrable : Integrable (fieldIntegrand radius c J (ψ t) x)
  /-- Real parts have continuous spatial derivatives through order two. -/
  re_smooth : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).re)
  /-- Imaginary parts have continuous spatial derivatives through order two. -/
  im_smooth : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).im)
  /-- Time evolution with kinetic, scalar-potential and dipolar terms. -/
  evolve : ∀ m, HasDerivAt (fun s => ψ s x m)
    (-I * (V * ψ t x m + (-(GrossPitaevskii.kineticCoeff mass : ℂ) *
       complexLaplacian (fun y => ψ t y m) x +
       (fieldCoupling J (dipolarField radius c J (ψ t) x) *ᵥ ψ t x) m))) t

/-!
## B. The spatial current and local number balance
-/

/-- Particle current of one spin component, with `κ = ℏ/(2m)`. -/
def current (κ : ℝ) (φ : Space 3 → ℂ) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => 2 * κ * ((φ x).re * Space.deriv i (fun y => (φ y).im) x -
    (φ x).im * Space.deriv i (fun y => (φ y).re) x)

private lemma deriv_current_coord (κ : ℝ) (u v : Space 3 → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : Fin 3) (x : Space 3) :
    Space.deriv i (fun y => 2 * κ * (u y * Space.deriv i v y - v y * Space.deriv i u y)) x =
      2 * κ * (u x * Space.deriv i (Space.deriv i v) x -
        v x * Space.deriv i (Space.deriv i u) x) := by
  have hdu := Space.deriv_differentiable hu i
  have hdv := Space.deriv_differentiable hv i
  have hu' := hu.differentiable (by decide)
  have hv' := hv.differentiable (by decide)
  change Space.deriv i ((2 * κ) • (u • Space.deriv i v - v • Space.deriv i u)) x = _
  rw [Space.deriv_const_smul _ ((hu'.smul hdv).sub (hv'.smul hdu)),
    Space.deriv_sub _ _ (hu'.smul hdv) (hv'.smul hdu)]
  simp only [Pi.smul_apply, Pi.sub_apply]
  rw [Space.deriv_smul (hu' x) (hdv x), Space.deriv_smul (hv' x) (hdu x)]
  simp only [smul_eq_mul]
  ring

/-- The divergence of a component's particle current is determined by its complex Laplacian. -/
lemma div_current (κ : ℝ) (φ : Space 3 → ℂ) (hu : ContDiff ℝ 2 (fun y => (φ y).re))
    (hv : ContDiff ℝ 2 (fun y => (φ y).im)) (x : Space 3) :
    Space.div (current κ φ) x = 2 * κ * (conj (φ x) * complexLaplacian φ x).im := by
  change (∑ i, Space.deriv i (fun y => 2 * κ * ((φ y).re * Space.deriv i (fun y => (φ y).im) y -
    (φ y).im * Space.deriv i (fun y => (φ y).re) y)) x) = _
  simp_rw [deriv_current_coord _ _ _ hu hv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [complexLaplacian, Space.laplacian_eq_sum_snd_deriv, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, ← Finset.mul_sum]
  ring

/-- A Hermitian local spin Hamiltonian contributes no source to the total particle current.
Its dependence on the spinor, the position and nonlocal fields is unrestricted. -/
lemma continuity_of_hermitian {κ V t : ℝ} {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → Space 3 → σ → ℂ} {x : Space 3}
    (hre : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).re))
    (him : ∀ m, ContDiff ℝ 2 (fun y => (ψ t y m).im))
    (hevolve : ∀ m, HasDerivAt (fun s => ψ s x m)
      (-I * (V * ψ t x m + (-(κ : ℂ) * complexLaplacian (fun y => ψ t y m) x +
        (H *ᵥ ψ t x) m))) t) :
    HasDerivAt (fun s => ∑ m, ‖ψ s x m‖ ^ 2)
      (-(∑ m, Space.div (current κ (fun y => ψ t y m)) x)) t := by
  have hr : (∑ m, conj (ψ t x m) * (H *ᵥ ψ t x) m).im = 0 :=
    hH.im_star_dotProduct_mulVec_self (ψ t x)
  rw [Complex.im_sum] at hr
  have hd (m : σ) := SpinorDynamics.hasDerivAt_population (hevolve m)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hd m
  convert hsum using 1
  change -(∑ m, Space.div (current κ (fun y => ψ t y m)) x) =
    ∑ m, 2 * (conj (ψ t x m) * (-(κ : ℂ) * complexLaplacian (fun y => ψ t y m) x +
      (H *ᵥ ψ t x) m)).im
  simp_rw [div_current _ _ (hre _) (him _)]
  have halg (z l w : ℂ) : 2 * (conj z * (-(κ : ℂ) * l + w)).im =
      -(2 * κ * (conj z * l).im) + 2 * (conj z * w).im := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  simp_rw [halg]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hr,
    mul_zero, add_zero]

/-- Summing over spin cancels the nonlocal interaction. A time derivative of the total
particle density equals minus the sum of the divergences of the component currents. -/
lemma IsSolutionAt.continuity {mass radius : {r : ℝ // 0 < r}} {c V t : ℝ}
    {J : Fin 3 → Matrix σ σ ℂ} {ψ : ℝ → Space 3 → σ → ℂ} {x : Space 3}
    (h : IsSolutionAt mass radius c J V ψ t x) :
    HasDerivAt (fun s => ∑ m, ‖ψ s x m‖ ^ 2)
      (-(∑ m, Space.div (current (GrossPitaevskii.kineticCoeff mass) (fun y => ψ t y m)) x)) t :=
  continuity_of_hermitian (fieldCoupling_isHermitian h.hermitian _) h.re_smooth h.im_smooth h.evolve

end ColdAtoms.DipolarContinuity
