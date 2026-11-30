/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarTrappedGP
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarZeemanFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Driven polar spinors in a three-dimensional harmonic trap

Every product oscillator eigenmode supports a global polar solution for arbitrary Zeeman driving.

## i. Overview

We use the unbounded anisotropic harmonic potential and the Cartesian spin-one matrices.
A common complex orbital multiplying a real director has identically zero spin density.
Both the spin contact interaction and the full dipolar field then vanish along the trajectory.
The density-contact coupling is zero in this exact sector.

## ii. Key results

- `orbital_eigen` gives the eigenvalue of the three-dimensional differential Hamiltonian.
- `polar_evolution` solves the driven dipolar spinor equation for every real time.
- `polar_energy` gives pointwise energy conservation along these solutions.
- `orbital_spectrum` identifies all Floquet multipliers on each noninteracting oscillator mode.

## iii. Table of contents

- A. Three-dimensional oscillator
- B. Polar dipolar evolution

## iv. References

- Y. Kawaguchi and M. Ueda, *Spinor Bose–Einstein condensates*. https://arxiv.org/abs/1001.2072
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHarmonicTrap

open DipolarTensor DipolarEuclidean DipolarZeemanFlow Matrix Constants
open scoped FourierTransform ComplexConjugate

/-- Each coordinate carries its own harmonic frequency and mass. -/
abbrev Trap := Fin 3 → QuantumMechanics.OneDimension.HarmonicOscillator

/-! ## A. Three-dimensional oscillator -/

/-- Cartesian product of three exact Physlib harmonic-oscillator wavefunctions. -/
def orbital (Q : Trap) (n : Fin 3 → ℕ) (x : Wave) : ℂ := ∏ j, (Q j).eigenfunction (n j) (x j)

/-- Energy of a product oscillator level. -/
def energy (Q : Trap) (n : Fin 3 → ℕ) : ℝ := ∑ j, (Q j).eigenValue (n j)

/-- Sum of the three differential Schrödinger operators, including the quadratic traps. -/
def hamiltonian (Q : Trap) (f : Wave → ℂ) (x : Wave) : ℂ :=
  ∑ j, (Q j).schrodingerOperator (fun r =>
    f (WithLp.toLp 2 (Function.update x.ofLp j r))) (x j)

private lemma line_const (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
    (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    Q.schrodingerOperator (fun r => c * f r) x = c * Q.schrodingerOperator f x := by
  simp only [QuantumMechanics.OneDimension.HarmonicOscillator.schrodingerOperator,
    deriv_const_mul_field']
  ring

private lemma hamiltonian_const (Q : Trap) (c : ℂ) (f : Wave → ℂ) (x : Wave) :
    hamiltonian Q (fun y => c * f y) x = c * hamiltonian Q f x := by
  simp only [hamiltonian, ← Finset.mul_sum, line_const]

lemma orbital_eigen (Q : Trap) (n : Fin 3 → ℕ) (x : Wave) :
    hamiltonian Q (orbital Q n) x = (energy Q n : ℂ) * orbital Q n x := by
  simp only [hamiltonian, energy, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  let c := ∏ k ∈ Finset.univ.erase j, (Q k).eigenfunction (n k) (x k)
  have hline (r : ℝ) : orbital Q n (WithLp.toLp 2 (Function.update x.ofLp j r)) =
      c * (Q j).eigenfunction (n j) r := by
    unfold orbital
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · simp
  have he := hline (x j)
  simp only [Function.update_eq_self, WithLp.toLp_ofLp] at he
  simp_rw [hline]
  rw [line_const, (Q j).schrodingerOperator_eigenfunction, he]
  ring

/-! ## B. Polar dipolar evolution -/

/-- Spin contact and full Fourier dipole field in angular-frequency units. -/
def interactionField (g c : ℝ) (S : Wave → Cartesian) (x : Wave) (b : Fin 3) : ℂ :=
  (g : ℂ) * S x b + c * 𝓕⁻ (fun k : Wave => ∑ a : Fin 3, (dipoleEntry b a k : ℂ) *
    𝓕 (fun y : Wave => (S y a : ℂ)) k) x

/-- Spinor time derivative for the trapped dipolar equation at zero density-contact coupling. -/
def gp (Q : Trap) (g c : ℝ) (B : Cartesian) (ψ : Wave → Fin 3 → ℂ) (x : Wave) (i : Fin 3) : ℂ :=
  let S := DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun (q : Fin 3 × Wave) => ψ q.2 q.1)
  (-Complex.I) * (hamiltonian Q (fun y => ψ y i) x / ℏ +
    (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne B *ᵥ ψ x) i +
    ∑ b, interactionField g c S x b * (DipolarSpinor.spinOne b *ᵥ ψ x) i)

/-- Oscillator phase in units set by the physical Planck constant. -/
def orbitalPhase (E t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (-Complex.I * (E / ℏ : ℝ)))

/-- Rotating polar director times its harmonic orbital. -/
def polarWave (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (d : Cartesian) (t : ℝ) (x : Wave) (i : Fin 3) : ℂ :=
  orbitalPhase (energy Q n) t * orbital Q n x * transport B hc t d i

/-- A scalar orbital times any real director has zero Cartesian spin density. -/
lemma polar_density (f : Wave → ℂ) (d : Cartesian) (x : Wave) :
    DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun q : Fin 3 × Wave => f q.2 * (d q.1 : ℂ)) x = 0 := by
  ext b
  fin_cases b <;> simp [DipolarSpinor.spinDensity, DipolarSpinor.spinOne, mulVec, dotProduct,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

private lemma phase_deriv (E t : ℝ) :
    HasDerivAt (orbitalPhase E) (orbitalPhase E t * (-Complex.I * (E / ℏ : ℝ))) t :=
  ((Complex.ofReal_hasDerivAt.mul_const _).cexp).congr_deriv (by simp [orbitalPhase])

/-- A global solution for any continuous spatially uniform field and arbitrary spin-contact
and dipole strengths. There is no transfer of population to other trap orbitals. -/
lemma polar_evolution (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (d : Cartesian) (g c t : ℝ) (x : Wave) (i : Fin 3) :
    HasDerivAt (fun s => polarWave Q n B hc d s x i)
      (gp Q g c (B t) (polarWave Q n B hc d t) x i) t := by
  let E := energy Q n
  let v := transport B hc t d
  have h := ((phase_deriv E t).mul_const (orbital Q n x)).mul
    (hasDerivAt_pi.mp (transport_deriv B hc d t) i).ofReal_comp
  apply h.congr_deriv
  have hS : DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun q : Fin 3 × Wave => polarWave Q n B hc d t q.2 q.1) = 0 :=
    funext fun y => polar_density (fun z => orbitalPhase E t * orbital Q n z) v y
  have horb : hamiltonian Q (fun y => polarWave Q n B hc d t y i) x =
      (orbitalPhase E t * (v i : ℂ)) * ((E : ℂ) * orbital Q n x) := by
    rw [← orbital_eigen Q n x, ← hamiltonian_const]
    congr 1
    funext y
    simp only [polarWave, E, v]
    ring
  simp only [gp, hS, horb, interactionField, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Real.fourier_eq, Real.fourierInv_eq]
  fin_cases i <;> simp [DipolarSpinor.fieldCoupling, DipolarSpinor.spinOne, mulVec, dotProduct,
    Fin.sum_univ_three, cross_apply, polarWave, E, v, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Local energy density with the factor one half for the self-consistent spin interaction.
The kinetic contribution uses the differential orbital Hamiltonian. -/
def energyDensity (Q : Trap) (g c : ℝ) (B : Cartesian) (ψ : Wave → Fin 3 → ℂ) (x : Wave) : ℝ :=
  let S := DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun (q : Fin 3 × Wave) => ψ q.2 q.1)
  (∑ i, (star (ψ x i) * hamiltonian Q (fun y => ψ y i) x).re) +
    ℏ * (B ⬝ᵥ S x + (∑ b, S x b * (interactionField g c S x b).re) / 2)

private lemma phase_norm (E t : ℝ) : ‖orbitalPhase E t‖ = 1 := by
  simp [orbitalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The full energy density in a driven harmonic polar eigenmode is time independent,
pointwise in space. The accumulated energy gain is exactly zero at every time. -/
lemma polar_energy (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (d : Cartesian) (g c t : ℝ) (x : Wave) :
    energyDensity Q g c (B t) (polarWave Q n B hc d t) x =
      energy Q n * ‖orbital Q n x‖ ^ 2 * (d ⬝ᵥ d) := by
  let E := energy Q n
  let v := transport B hc t d
  have hS : DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun q : Fin 3 × Wave => polarWave Q n B hc d t q.2 q.1) = 0 :=
    funext fun y => polar_density (fun z => orbitalPhase E t * orbital Q n z) v y
  have horb (i : Fin 3) : hamiltonian Q (fun y => polarWave Q n B hc d t y i) x =
      (E : ℂ) * polarWave Q n B hc d t x i := by
    have h (y : Wave) : polarWave Q n B hc d t y i =
        (orbitalPhase E t * (v i : ℂ)) * orbital Q n y := by simp [polarWave, E, v]; ring
    simp_rw [h, hamiltonian_const, orbital_eigen]
    dsimp [E]; ring
  have hj (i : Fin 3) : (star (polarWave Q n B hc d t x i) *
      hamiltonian Q (fun y => polarWave Q n B hc d t y i) x).re =
      E * ‖orbital Q n x‖ ^ 2 * (v i * v i) := by
    rw [horb, mul_left_comm, mul_comm (star _)]
    change ((E : ℂ) * (_ * conj _)).re = _
    rw [Complex.mul_conj, ← Complex.sq_norm]
    simp [polarWave, phase_norm, mul_pow, v, E, ← sq]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp only [energyDensity, hS, Pi.zero_apply, dotProduct_zero, zero_mul, Finset.sum_const_zero,
    zero_div, add_zero, mul_zero, hj, ← Finset.mul_sum]
  exact congrArg (E * ‖orbital Q n x‖ ^ 2 * ·) (transport_dot B hc d d t)

/-- A linear trapped spinor of arbitrary polarization on one spatial orbital. -/
def orbitalSpinor (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (z : Fin 3 → ℂ) (t : ℝ) (x : Wave) (i : Fin 3) : ℂ :=
  orbitalPhase (energy Q n) t * orbital Q n x * spinor B hc t z i

/-- For zero interaction strengths, the oscillator and Zeeman dynamics separate exactly
on each product orbital, including nonpolar initial spin states. -/
lemma orbital_schrodinger (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (z : Fin 3 → ℂ) (t : ℝ) (x : Wave) (i : Fin 3) :
    HasDerivAt (fun s => orbitalSpinor Q n B hc z s x i)
      (gp Q 0 0 (B t) (orbitalSpinor Q n B hc z t) x i) t := by
  let E := energy Q n
  let ψ := spinor B hc t z
  let C := orbitalPhase E t * orbital Q n x
  have horb : hamiltonian Q (fun y => orbitalSpinor Q n B hc z t y i) x =
      (E : ℂ) * (C * ψ i) := by
    have hh (y : Wave) : orbitalSpinor Q n B hc z t y i =
        (orbitalPhase E t * ψ i) * orbital Q n y := by simp [orbitalSpinor, E, ψ]; ring
    simp_rw [hh, hamiltonian_const, orbital_eigen]
    dsimp [E, C]; ring
  have hz : orbitalSpinor Q n B hc z t x = C • ψ := rfl
  have hd := (hasDerivAt_pi.mp ((spinor_schrodinger B hc z).2 t) i)
  apply (((phase_deriv E t).mul_const (orbital Q n x)).mul hd).congr_deriv
  simp only [gp, interactionField, Complex.ofReal_zero, zero_mul, add_zero, Finset.sum_const_zero,
    horb, hz, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, C, ψ, Complex.ofReal_div]
  ring

/-- The one-orbital Floquet matrix for linear Zeeman dynamics includes the oscillator phase. -/
def orbitalMonodromy (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (P : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  orbitalPhase (energy Q n) P • monodromy B hc P

/-- One period of the orbital propagator acts on any initial spin amplitude. -/
lemma orbitalMonodromy_action (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (P : ℝ) (z : Fin 3 → ℂ) : orbitalMonodromy Q n B hc P *ᵥ z =
      orbitalPhase (energy Q n) P • spinor B hc P z := by
  rw [orbitalMonodromy, Matrix.smul_mulVec, monodromy_action]

/-- On a fixed oscillator level the three spin Floquet multipliers acquire the common
orbital phase. The polynomial test includes degenerate multipliers. -/
lemma orbital_spectrum (Q : Trap) (n : Fin 3 → ℕ) (B : ℝ → Cartesian) (hc : Continuous B)
    (P : ℝ) (z : ℂ) :
    orbitalPhase (energy Q n) P * z ∈ spectrum ℂ (orbitalMonodromy Q n B hc P) ↔
      z = 1 ∨ z ^ 2 + (1 - (monodromy B hc P).trace) * z + 1 = 0 := by
  let r := Units.mk0 (orbitalPhase (energy Q n) P) (Complex.exp_ne_zero _)
  exact (spectrum.smul_mem_smul_iff (r := r)).trans (mem_floquet_spectrum B hc P z)

end ColdAtoms.DipolarHarmonicTrap
