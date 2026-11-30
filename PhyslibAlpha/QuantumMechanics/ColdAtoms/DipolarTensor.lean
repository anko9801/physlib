/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
/-!
# Dipolar interaction in momentum space

The tensor of magnetic dipole–dipole interaction has one longitudinal and two transverse modes.

## i. Overview

For a nonzero momentum in the direction of the unit vector `n`, the contact-subtracted
interaction symbol is `c (3 n nᵀ − I)`. Here `c` contains the coupling and Fourier convention.
The sign is the one for an interaction energy with real-space tensor proportional to
`(I − 3 r̂ r̂ᵀ)/r³`. We take the Fourier symbol as input. We use it to calculate the angular
dependence of the polarized gas and the transformation of all components under rotations.
The zero momentum mode depends on a boundary convention and is excluded from the sampled modes.

## ii. Key results

- `tensor_longitudinal`, `tensor_transverse` give the longitudinal and transverse eigenvalues.
- `tensor_from_magnetostatic_constraints` relates the tensor to the Fourier-space Maxwell equations.
- `polarized_symbol` gives the projected multiplier `c (3 cos² θ − 1)`.
- `tensor_covariant` shows how to rotate the whole tensor when changing spin and spatial frames.
- `sampledKernel_reciprocal` proves site reciprocity for a real cosine Fourier synthesis.

## iii. Table of contents

- A. Tensor, polarizations and rotations
- B. Finite Fourier synthesis

## iv. References

- M. O. Borgh, J. Lovegrove and J. Ruostekoski, *Internal structure and stability of vortices
  in a dipolar spinor Bose–Einstein condensate*, Eqs. (8)–(11), Appendix A.
  https://eprints.soton.ac.uk/407674/1/dipolar_structure_pra_final.pdf
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarTensor

open Matrix

/-!
## A. Tensor, polarizations and rotations
-/

/-- A vector of three Cartesian components in an orthonormal spatial frame. -/
abbrev Cartesian := Fin 3 → ℝ

/-- The Fourier-space interaction tensor with its overall coupling absorbed into `c`.
Its physical direction argument is a unit vector. -/
def tensor (c : ℝ) (n : Cartesian) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 * c) • vecMulVec n n - c • 1

/-- The tensor is symmetric under exchange of spin components. -/
lemma tensor_transpose (c : ℝ) (n : Cartesian) : (tensor c n)ᵀ = tensor c n := by
  simp [tensor, transpose_vecMulVec]

/-- The contact-subtracted dipolar tensor is traceless for a unit direction. -/
lemma tensor_trace (c : ℝ) {n : Cartesian} (hn : n ⬝ᵥ n = 1) : (tensor c n).trace = 0 := by
  simp [tensor, trace_vecMulVec, hn]
  ring

/-- The field comprises a longitudinal projection and an isotropic subtraction. -/
lemma tensor_mulVec (c : ℝ) (n v : Cartesian) :
    tensor c n *ᵥ v = (3 * c * (n ⬝ᵥ v)) • n - c • v := by
  rw [tensor, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, one_mulVec]
  funext i
  change 3 * c * (n i * (n ⬝ᵥ v)) - c * v i = 3 * c * (n ⬝ᵥ v) * n i - c * v i
  ring

/-- In a nonzero Fourier mode the demagnetizing field `H` is longitudinal (curl-free) and
`n · (H + M) = 0` (no magnetic charge). The interaction field after the isotropic
contact subtraction is then `−3c H − c M`. -/
lemma tensor_from_magnetostatic_constraints (c : ℝ) {n M H : Cartesian}
    (hn : n ⬝ᵥ n = 1) (hcurl : ∃ α : ℝ, H = α • n) (hdiv : n ⬝ᵥ (H + M) = 0) :
    tensor c n *ᵥ M = (-3 * c) • H - c • M := by
  obtain ⟨α, rfl⟩ := hcurl
  rw [dotProduct_add, dotProduct_smul, hn, smul_eq_mul, mul_one] at hdiv
  rw [tensor_mulVec, smul_smul, eq_neg_of_add_eq_zero_left hdiv]
  congr 2
  ring

/-- Longitudinal spin polarization has eigenvalue `2c`. -/
lemma tensor_longitudinal (c : ℝ) {n : Cartesian} (hn : n ⬝ᵥ n = 1) :
    tensor c n *ᵥ n = (2 * c) • n := by
  rw [tensor_mulVec, hn]
  funext i
  simp [Pi.smul_apply]
  ring

/-- Every transverse spin polarization has eigenvalue `−c`. -/
lemma tensor_transverse (c : ℝ) {n v : Cartesian} (hv : n ⬝ᵥ v = 0) :
    tensor c n *ᵥ v = (-c) • v := by
  simp [tensor_mulVec, hv]

/-- For a unit polarization `v`, the longitudinal cosine `n · v` fixes the scalar multiplier. -/
lemma polarized_symbol (c : ℝ) (n : Cartesian) {v : Cartesian} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ (tensor c n *ᵥ v) = c * (3 * (n ⬝ᵥ v) ^ 2 - 1) := by
  rw [tensor_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, hv, dotProduct_comm v n]
  simp only [smul_eq_mul]
  ring

/-- An orthogonal change of frame rotates the full dipolar field with its polarization.
This allows simultaneous rotation of the momentum direction and spin components. -/
lemma tensor_covariant (c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (n v : Cartesian) : tensor c (R *ᵥ n) *ᵥ (R *ᵥ v) = R *ᵥ (tensor c n *ᵥ v) := by
  have hdot : (R *ᵥ n) ⬝ᵥ (R *ᵥ v) = n ⬝ᵥ v := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec R n (R *ᵥ v), mulVec_mulVec, hR, one_mulVec]
  rw [tensor_mulVec, tensor_mulVec, hdot, mulVec_sub, mulVec_smul, mulVec_smul]

/-!
## B. Finite Fourier synthesis
-/

/-- A nonzero wave vector, represented by its magnitude and unit direction. -/
structure Mode where
  /-- Unit wave-vector direction. -/
  direction : Cartesian
  /-- Direction normalization. -/
  unit : direction ⬝ᵥ direction = 1
  /-- Magnitude of the wave vector. -/
  waveNumber : ℝ
  /-- The zero mode is excluded. -/
  pos : 0 < waveNumber

/-- Real finite Fourier synthesis of the dipolar convolution kernel. Each cosine
represents a pair of opposite wave vectors. The weights include the quadrature and coupling. -/
def sampledKernel {κ : Type*} [Fintype κ] (modes : κ → Mode) (weight : κ → ℝ)
    (x y : Cartesian) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ k, Real.cos ((modes k).waveNumber * ((modes k).direction ⬝ᵥ (x - y))) •
    tensor (weight k) (modes k).direction

/-- Exchanging source and observation sites transposes the convolution kernel. -/
lemma sampledKernel_reciprocal {κ : Type*} [Fintype κ] (modes : κ → Mode) (weight : κ → ℝ)
    (x y : Cartesian) : (sampledKernel modes weight x y)ᵀ = sampledKernel modes weight y x := by
  rw [sampledKernel, sampledKernel, transpose_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [transpose_smul, tensor_transpose, ← neg_sub x y, dotProduct_neg, mul_neg, Real.cos_neg]

end ColdAtoms.DipolarTensor
