/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarTensor
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.SpinorDynamics
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FinCases
/-!
# Nonlocal mean-field dynamics of a dipolar spinor condensate

A finite spatial discretization with a Hermitian kinetic term conserves total particle number.

## i. Overview

On finitely many equally weighted sites we compute the spin density as `ψ† Jα ψ`. The three
components of this density are convolved with the real dipolar interaction tensor. The
resulting field multiplies the spin matrices locally, while the kinetic matrix can couple
different sites. The dipolar Hamiltonian thus depends on all spinor amplitudes.

Energies are expressed as angular frequencies. The tensor weights include the cell-volume
factor and the interaction coefficient divided by `ℏ`. The interaction can use the finite
Fourier synthesis in `DipolarTensor.sampledKernel`. The conservation proof applies to every
solution of these discrete equations and makes no convergence assumption.

## ii. Key results

- `spinOne_isHermitian`, `spinOne_casimir` check the physical spin-1 matrices in a Cartesian basis.
- `hasDerivAt_interactionEnergy` derives the field as the first variation of the spin energy.
- `hamiltonian_isHermitian` includes all three components of the nonlinear nonlocal field.
- `particleNumber_eq` proves global conservation for the dipolar spinor evolution.

## iii. Table of contents

- A. Spin density and the nonlocal Hamiltonian
- B. Particle-number conservation
- C. Spin-one condensates

## iv. References

- M. O. Borgh, J. Lovegrove and J. Ruostekoski, *Internal structure and stability of vortices
  in a dipolar spinor Bose–Einstein condensate*, Eqs. (1)–(11).
  https://eprints.soton.ac.uk/407674/1/dipolar_structure_pra_final.pdf
- S. Yi and H. Pu, *Spontaneous spin textures in dipolar spinor condensates*,
  Phys. Rev. Lett. 97, 020401 (2006). https://arxiv.org/abs/cond-mat/0606099
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarSpinor

open Matrix DipolarTensor Complex
open scoped ComplexConjugate

variable {site σ : Type*} [Fintype site] [Fintype σ]

/-!
## A. Spin density and the nonlocal Hamiltonian
-/

/-- Spin density at each site in the three Cartesian directions. The complex spinor
is unnormalized so that the density scales with the local number of particles. -/
def spinDensity (J : Fin 3 → Matrix σ σ ℂ) (ψ : σ × site → ℂ) (x : site) : Cartesian :=
  fun a => (star (fun m => ψ (m, x)) ⬝ᵥ (J a *ᵥ fun m => ψ (m, x))).re

/-- Field at a site from the spins at *all* source sites. -/
def convolve (K : site → site → Matrix (Fin 3) (Fin 3) ℝ) (S : site → Cartesian)
    (x : site) : Cartesian := ∑ y, K x y *ᵥ S y

/-- Interaction pairing of two spin density profiles. -/
def pairing (K : site → site → Matrix (Fin 3) (Fin 3) ℝ) (S U : site → Cartesian) : ℝ :=
  ∑ x, S x ⬝ᵥ convolve K U x

/-- A reciprocal interaction has a symmetric pairing of spin density profiles. -/
lemma pairing_comm {K : site → site → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ x y, (K x y)ᵀ = K y x) (S U : site → Cartesian) :
    pairing K S U = pairing K U S := by
  simp only [pairing, convolve, dotProduct_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [← hK y x, dotProduct_transpose_mulVec]

private lemma pairing_add_smul (K : site → site → Matrix (Fin 3) (Fin 3) ℝ)
    (S U V : site → Cartesian) (a : ℝ) :
    pairing K (S + a • U) V = pairing K S V + a * pairing K U V := by
  simp [pairing, Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Dipolar mean-field interaction energy. The factor of one half avoids double counting
source and observation sites. -/
def interactionEnergy (K : site → site → Matrix (Fin 3) (Fin 3) ℝ) (S : site → Cartesian) : ℝ :=
  pairing K S S / 2

/-- The first variation of the interaction energy along `U` is the pairing of `U` with
the dipolar field of `S`. Finite Fourier synthesis supplies the reciprocity hypothesis. -/
lemma hasDerivAt_interactionEnergy {K : site → site → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ x y, (K x y)ᵀ = K y x) (S U : site → Cartesian) :
    HasDerivAt (fun a : ℝ => interactionEnergy K (S + a • U)) (pairing K U S) 0 := by
  have hpoly (a : ℝ) : interactionEnergy K (S + a • U) =
      interactionEnergy K S + a * pairing K U S + a ^ 2 * interactionEnergy K U := by
    rw [interactionEnergy, pairing_add_smul, pairing_comm hK S, pairing_comm hK U,
      pairing_add_smul, pairing_add_smul, pairing_comm hK S U]
    unfold interactionEnergy
    ring
  simp_rw [hpoly]
  convert ((hasDerivAt_const 0 (interactionEnergy K S)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (pairing K U S))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (interactionEnergy K U)) using 1
  · rfl
  · simp

/-- Matrix of the local coupling `B · J` acting on a spinor. -/
def fieldCoupling (J : Fin 3 → Matrix σ σ ℂ) (B : Cartesian) : Matrix σ σ ℂ :=
  ∑ a, B a • J a

omit [Fintype σ] in
/-- A real dipolar field gives a Hermitian coupling for Hermitian spin operators. -/
lemma fieldCoupling_isHermitian {J : Fin 3 → Matrix σ σ ℂ} (hJ : ∀ a, (J a).IsHermitian)
    (B : Cartesian) : (fieldCoupling J B).IsHermitian := by
  rw [fieldCoupling, Fin.sum_univ_three]
  have hs (a : Fin 3) := (hJ a).smul (IsSelfAdjoint.all (B a))
  exact ((hs 0).add (hs 1)).add (hs 2)

variable [DecidableEq site]

/-- The kinetic and trap terms `T` plus the self-consistent local action of the
dipolar mean field. Rows and columns index (spin component, spatial site). -/
def hamiltonian (T : Matrix (σ × site) (σ × site) ℂ)
    (K : site → site → Matrix (Fin 3) (Fin 3) ℝ) (J : Fin 3 → Matrix σ σ ℂ)
    (ψ : σ × site → ℂ) : Matrix (σ × site) (σ × site) ℂ :=
  T + blockDiagonal (fun x => fieldCoupling J (convolve K (spinDensity J ψ) x))

/-- Hermiticity holds at each instantaneous spinor, even though its interaction matrix
depends nonlinearly on the wavefunction. -/
lemma hamiltonian_isHermitian {T : Matrix (σ × site) (σ × site) ℂ} (hT : T.IsHermitian)
    (K : site → site → Matrix (Fin 3) (Fin 3) ℝ)
    {J : Fin 3 → Matrix σ σ ℂ} (hJ : ∀ a, (J a).IsHermitian) (ψ : σ × site → ℂ) :
    (hamiltonian T K J ψ).IsHermitian :=
  hT.add (isHermitian_blockDiagonal_iff.mpr fun _ => fieldCoupling_isHermitian hJ _)

/-!
## B. Particle-number conservation
-/

/-- Number of particles summed over every spin component and spatial site. A fixed common
cell volume can equivalently be absorbed into the site amplitudes. -/
def particleNumber (ψ : σ × site → ℂ) : ℝ := ∑ i, ‖ψ i‖ ^ 2

omit [DecidableEq site] in
/-- At a given time the density rates from a Hermitian nonlinear Hamiltonian sum to zero. -/
lemma hasDerivAt_particleNumber {H : Matrix (σ × site) (σ × site) ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → σ × site → ℂ} {t : ℝ}
    (hd : ∀ i, HasDerivAt (fun s => ψ s i) (-I * (H *ᵥ ψ t) i) t) :
    HasDerivAt (fun s => particleNumber (ψ s)) 0 t := by
  have hcomp (i : σ × site) : HasDerivAt (fun s => ‖ψ s i‖ ^ 2)
      (2 * (conj (ψ t i) * (H *ᵥ ψ t) i).im) t := by
    apply SpinorDynamics.hasDerivAt_population (Ω := 0)
    simpa using hd i
  have hr : (∑ i, conj (ψ t i) * (H *ᵥ ψ t) i).im = 0 :=
    hH.im_star_dotProduct_mulVec_self (ψ t)
  rw [Complex.im_sum] at hr
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hcomp i
  rw [← Finset.mul_sum, hr, mul_zero] at hs
  exact hs

/-- Total particle number is conserved with kinetic hopping, real finite-mode dipolar
convolution, and self-consistent spin mixing. The kinetic or trapping matrix may vary in time. -/
lemma particleNumber_eq {κ : Type*} [Fintype κ] (position : site → Cartesian)
    (modes : κ → Mode) (weight : κ → ℝ)
    {T : ℝ → Matrix (σ × site) (σ × site) ℂ} (hT : ∀ t, (T t).IsHermitian)
    {J : Fin 3 → Matrix σ σ ℂ} (hJ : ∀ a, (J a).IsHermitian) {ψ : ℝ → σ × site → ℂ}
    (hd : ∀ t i, HasDerivAt (fun s => ψ s i) (-I *
      (hamiltonian (T t) (fun x y => sampledKernel modes weight (position x) (position y))
        J (ψ t) *ᵥ ψ t) i) t) (t₁ t₂ : ℝ) :
    particleNumber (ψ t₁) = particleNumber (ψ t₂) := by
  have h (t : ℝ) := hasDerivAt_particleNumber
    (hamiltonian_isHermitian (hT t) _ hJ (ψ t)) (hd t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t₁ t₂

/-!
## C. Spin-one condensates
-/

/-- Spin-one generators in the Cartesian basis, `(Jₐ)ᵦ𝛾 = −i εₐᵦ𝛾`, in units of `ℏ`. -/
def spinOne : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 0, 0, -I; 0, I, 0], !![0, 0, I; 0, 0, 0; -I, 0, 0],
    !![0, -I, 0; I, 0, 0; 0, 0, 0]]

/-- All three spin-one amplitudes are coupled by Hermitian generators. -/
lemma spinOne_isHermitian (a : Fin 3) : (spinOne a).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [spinOne]

/-- The total squared spin of the triplet is `s(s+1) = 2`. -/
lemma spinOne_casimir : (∑ a, spinOne a * spinOne a) = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinOne, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.one_apply]

end ColdAtoms.DipolarSpinor
