/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# The dipolar potential of a Thomas–Fermi spheroid

The potential of an axisymmetric parabolic density is a quartic polynomial fixed by one shape
function.

## i. Overview

A Thomas–Fermi spheroid has radial and axial radii `R`, `R_z`, aspect ratio `κ = R / R_z` and
`D = R² - R_z²`. The solution of `∇² φ = -n` inside the cloud is
`φ = (n₀ / 4) (I₀ / 2 - Σ Iᵢ xᵢ² + (1/2) Σ Iᵢⱼ xᵢ² xⱼ²)`. For a spheroid every index integral
`Iᵢ`, `Iᵢⱼ` is elementary in the shape function `f(κ)`, which also fixes the dipolar potential of
a cloud polarized along the axis. The shape function is kept as a field of the structure, with
only its sign recorded: positive for prolate and negative for oblate clouds. Its closed form in
`artanh √(1 - κ²)` is not used. The sphere `R = R_z`, a removable singularity of
these formulas, is excluded.

Everything the cold-atom modules need about the spheroid is collected here: the index integrals
and their Poisson relations, the coefficients and second derivatives of `φ`, the dipolar
potential of the axially polarized cloud, the in-plane anisotropy factor `A(κ)`, the quadrupole
factor `Q(κ)`, and the integrals `j_l` of the `m = l` surface modes with their recursion.

## ii. Key results

- `poisson` verifies `∇² φ = -n` and `zz_potential` reproduces the axially polarized potential.
- `anisotropy_eq` and `quadrupoleFactor_eq` express `A(κ)` and `Q(κ)` by index integrals.
- `surfaceJ_one` and `two_mul_surfaceJ_sub` tie the surface integrals to `I_xz` and `Q(κ)`.

## iii. Table of contents

- A. The spheroid
- B. Index integrals
- C. The potential and its second derivatives
- D. Shape factors
- E. Surface integrals

## iv. References

- D. H. J. O'Dell, S. Giovanazzi and C. Eberlein, *Exact hydrodynamics of a trapped dipolar
  Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevLett.92.250401
- C. Eberlein, S. Giovanazzi and D. H. J. O'Dell, *Exact solution of the Thomas–Fermi equation
  for a trapped Bose–Einstein condensate with dipole-dipole interactions*.
  https://doi.org/10.1103/PhysRevA.71.033618
-/

@[expose] public noncomputable section

namespace ColdAtoms

/-! ## A. The spheroid -/

/-- A Thomas–Fermi spheroid with radial radius `R`, axial radius `R_z` and dipolar shape
function value `f = f(R / R_z)`. -/
structure Spheroid where
  /-- The radial Thomas–Fermi radius. -/
  R : ℝ
  /-- The axial Thomas–Fermi radius. -/
  Rz : ℝ
  /-- The value of the dipolar shape function at the aspect ratio. -/
  f : ℝ
  R_pos : 0 < R
  Rz_pos : 0 < Rz
  R_ne_Rz : R ≠ Rz
  /-- The shape function is positive for prolate and negative for oblate clouds. -/
  f_div_neg : f / (R ^ 2 - Rz ^ 2) < 0

namespace Spheroid

variable (S : Spheroid)

/-- The aspect ratio `κ = R / R_z`. -/
def κ : ℝ := S.R / S.Rz

/-- The difference `D = R² - R_z²` of the squared radii. -/
def D : ℝ := S.R ^ 2 - S.Rz ^ 2

lemma R_ne_zero : S.R ≠ 0 := S.R_pos.ne'

lemma Rz_ne_zero : S.Rz ≠ 0 := S.Rz_pos.ne'

lemma D_ne_zero : S.D ≠ 0 := by
  intro h
  have : S.R ^ 2 = S.Rz ^ 2 := by rw [D] at h; linarith
  exact S.R_ne_Rz ((pow_left_inj₀ S.R_pos.le S.Rz_pos.le two_ne_zero).1 this)

lemma κ_sq : S.κ ^ 2 = S.R ^ 2 / S.Rz ^ 2 := by rw [κ, div_pow]

lemma κ_sq_sub_one : S.κ ^ 2 - 1 = S.D / S.Rz ^ 2 := by
  rw [κ_sq, D, div_sub_one (pow_ne_zero 2 S.Rz_ne_zero)]

lemma κ_sq_sub_one_ne_zero : S.κ ^ 2 - 1 ≠ 0 := by
  rw [κ_sq_sub_one]; exact div_ne_zero S.D_ne_zero (pow_ne_zero 2 S.Rz_ne_zero)

/-- `R² / D = κ² / (κ² - 1)`. -/
lemma R_sq_div_D : S.R ^ 2 / S.D = S.κ ^ 2 / (S.κ ^ 2 - 1) := by
  have hD : S.R ^ 2 - S.Rz ^ 2 ≠ 0 := S.D_ne_zero
  have := S.Rz_ne_zero
  rw [κ_sq, D]
  field_simp

/-! ## B. Index integrals -/

/-- The index integral `I_x = I_y`. -/
def Ix : ℝ := (2 + S.f) / 3

/-- The index integral `I_z`. -/
def Iz : ℝ := 2 * (1 - S.f) / 3

/-- The index integral `I_xx = I_xy = I_yy`. -/
def Ixx : ℝ := (1 / S.R ^ 2 + S.f / (2 * S.D)) / 2

/-- The index integral `I_xz = I_yz`. -/
def Ixz : ℝ := -S.f / S.D

/-- The index integral `I_zz`. -/
def Izz : ℝ := 2 / 3 * (1 / S.Rz ^ 2 + S.f / S.D)

/-- The index integral `I_xxz`, by partial fractions in the integral representation. -/
def Ixxz : ℝ := (S.Ixz - S.Ixx) / S.D

/-- The quadratic Poisson relations `2 I_x + I_z = 2` and `I_x - I_z = f`. -/
lemma Ix_Iz : 2 * S.Ix + S.Iz = 2 ∧ S.Ix - S.Iz = S.f := by
  constructor <;> simp only [Ix, Iz] <;> ring

/-- The mixed index integral is positive. -/
lemma Ixz_pos : 0 < S.Ixz := by
  rw [Ixz, neg_div]; exact neg_pos.2 S.f_div_neg

/-- The in-plane anisotropy factor never exceeds one: `A(κ) = 1 - R² I_xz / 2`. -/
lemma two_mul_R_sq_mul_Ixx : 2 * S.R ^ 2 * S.Ixx = 1 - S.R ^ 2 * S.Ixz / 2 := by
  have := S.R_ne_zero; have := S.D_ne_zero
  simp only [Ixx, Ixz]
  field_simp
  ring

/-- The radial quartic Poisson relation `2 I_xx + I_xz / 2 = 1 / R²`. -/
lemma poisson_radial : 2 * S.Ixx + S.Ixz / 2 = 1 / S.R ^ 2 := by
  have := S.D_ne_zero
  simp only [Ixx, Ixz]
  field_simp
  ring

/-- The axial quartic Poisson relation `I_xz + (3/2) I_zz = 1 / R_z²`. -/
lemma poisson_axial : S.Ixz + 3 / 2 * S.Izz = 1 / S.Rz ^ 2 := by
  have := S.D_ne_zero
  simp only [Ixz, Izz]
  field_simp
  ring

/-! ## C. The potential and its second derivatives -/

/-- Thomas–Fermi density with central value `n₀`. -/
def density (n₀ x y z : ℝ) : ℝ := n₀ * (1 - (x ^ 2 + y ^ 2) / S.R ^ 2 - z ^ 2 / S.Rz ^ 2)

/-- Coefficient `-n₀ I_x / 4` of `ρ²` in the potential `φ`. -/
def a₁ (n₀ : ℝ) : ℝ := -(n₀ / 4) * S.Ix

/-- Coefficient `-n₀ I_z / 4` of `z²` in the potential `φ`. -/
def a₂ (n₀ : ℝ) : ℝ := -(n₀ / 4) * S.Iz

/-- Coefficient `n₀ I_xx / 8` of `ρ⁴` in the potential `φ`. -/
def a₃ (n₀ : ℝ) : ℝ := n₀ / 8 * S.Ixx

/-- Coefficient `n₀ I_xz / 4` of `ρ² z²` in the potential `φ`. -/
def a₄ (n₀ : ℝ) : ℝ := n₀ / 4 * S.Ixz

/-- Coefficient `n₀ I_zz / 8` of `z⁴` in the potential `φ`. -/
def a₅ (n₀ : ℝ) : ℝ := n₀ / 8 * S.Izz

/-- `∂ₓ² φ` of `φ = a₀ + a₁ ρ² + a₂ z² + a₃ ρ⁴ + a₄ ρ² z² + a₅ z⁴`. -/
def φxx (n₀ x y z : ℝ) : ℝ :=
  2 * S.a₁ n₀ + 12 * S.a₃ n₀ * x ^ 2 + 4 * S.a₃ n₀ * y ^ 2 + 2 * S.a₄ n₀ * z ^ 2

/-- `∂ᵧ² φ`. -/
def φyy (n₀ x y z : ℝ) : ℝ :=
  2 * S.a₁ n₀ + 4 * S.a₃ n₀ * x ^ 2 + 12 * S.a₃ n₀ * y ^ 2 + 2 * S.a₄ n₀ * z ^ 2

/-- `∂_z² φ`. -/
def φzz (n₀ x y z : ℝ) : ℝ :=
  2 * S.a₂ n₀ + 2 * S.a₄ n₀ * (x ^ 2 + y ^ 2) + 12 * S.a₅ n₀ * z ^ 2

/-- `∂ₓ ∂_z φ`. -/
def φxz (n₀ x z : ℝ) : ℝ := 4 * S.a₄ n₀ * x * z

/-- `∂ᵧ ∂_z φ`. -/
def φyz (n₀ y z : ℝ) : ℝ := 4 * S.a₄ n₀ * y * z

/-- The quartic potential solves `∇² φ = -n` inside the cloud. -/
lemma poisson (n₀ x y z : ℝ) :
    S.φxx n₀ x y z + S.φyy n₀ x y z + S.φzz n₀ x y z = -S.density n₀ x y z := by
  have := S.R_ne_zero; have := S.Rz_ne_zero; have := S.D_ne_zero
  simp only [φxx, φyy, φzz, a₁, a₂, a₃, a₄, a₅, Ix, Iz, Ixx, Ixz, Izz, density]
  field_simp
  ring

/-- The coefficients reproduce the dipolar potential of a cloud polarized along `z`
(O'Dell, Giovanazzi and Eberlein). -/
lemma zz_potential (n₀ x y z : ℝ) :
    -(S.φzz n₀ x y z + S.density n₀ x y z / 3) =
      n₀ / 3 * ((x ^ 2 + y ^ 2) / S.R ^ 2 - 2 * z ^ 2 / S.Rz ^ 2 -
        S.f * (1 - 3 / 2 * ((x ^ 2 + y ^ 2 - 2 * z ^ 2) / S.D))) := by
  have := S.R_ne_zero; have := S.Rz_ne_zero; have := S.D_ne_zero
  simp only [φzz, a₂, a₄, a₅, Iz, Ixz, Izz, density]
  field_simp
  ring

/-- At the centre the dipolar curvature `-∂_z² φ` is `n₀ (1 - f) / 3`. -/
lemma center_curvature (n₀ : ℝ) : -S.φzz n₀ 0 0 0 = n₀ * (1 - S.f) / 3 := by
  simp only [φzz, a₂, Iz]
  ring

/-! ## D. Shape factors -/

/-- The in-plane anisotropy factor `A(κ) = 2 R² I_xx`. -/
def anisotropy : ℝ := 2 * S.R ^ 2 * S.Ixx

/-- The anisotropy is strictly below its contact value `1`. -/
lemma anisotropy_lt_one : S.anisotropy < 1 := by
  rw [anisotropy, two_mul_R_sq_mul_Ixx]
  have := mul_pos (pow_pos S.R_pos 2) S.Ixz_pos
  linarith

lemma anisotropy_eq : S.anisotropy = 1 + S.κ ^ 2 * S.f / (2 * (S.κ ^ 2 - 1)) := by
  have hD : S.R ^ 2 - S.Rz ^ 2 ≠ 0 := S.D_ne_zero
  have := S.R_ne_zero; have := S.Rz_ne_zero
  rw [anisotropy, Ixx, κ_sq, D]
  field_simp

/-- `R² I_xz = -κ² f / (κ² - 1)`, the dipolar part of the radial equilibrium. -/
lemma R_sq_mul_Ixz : S.R ^ 2 * S.Ixz = -(S.κ ^ 2 * S.f / (S.κ ^ 2 - 1)) := by
  have hD : S.R ^ 2 - S.Rz ^ 2 ≠ 0 := S.D_ne_zero
  have := S.R_ne_zero; have := S.Rz_ne_zero
  rw [Ixz, κ_sq, D]
  field_simp

/-- The quadrupole factor of the aspect ratio. -/
def quadrupoleFactor : ℝ :=
  S.κ ^ 2 / (S.κ ^ 2 - 1) * (1 + (S.κ ^ 2 + 4) * S.f / (2 * (S.κ ^ 2 - 1)))

/-- The quadrupole factor is `2 R² (I_xz - R² I_xxz)`. -/
lemma quadrupoleFactor_eq : S.quadrupoleFactor = 2 * S.R ^ 2 * (S.Ixz - S.R ^ 2 * S.Ixxz) := by
  have hR := S.R_ne_zero; have hRz := S.Rz_ne_zero; have hD := S.D_ne_zero
  have hκ := S.κ_sq_sub_one_ne_zero
  simp only [quadrupoleFactor, Ixxz, Ixz, Ixx, κ_sq, D] at *
  field_simp
  ring

/-! ## E. Surface integrals -/

/-- The dimensionless integrals `k_l = R^{2l-2} K_l`, by their recursion in the aspect ratio,
starting from `k₁ = I_x`. Index `0` is unused. -/
def surfaceK : ℕ → ℝ
  | 0 => 0
  | 1 => S.Ix
  | l + 2 => ((2 * (l + 2 : ℝ) - 1) * S.κ ^ 2 * surfaceK (l + 1) - 2) /
      (2 * (l + 2 : ℝ) * (S.κ ^ 2 - 1))

/-- The dimensionless integrals `j_l = R^{2l} J_l` entering the `m = l` surface modes. Index `0`
is unused. -/
def surfaceJ : ℕ → ℝ
  | 0 => 0
  | 1 => S.R ^ 2 * S.Ixz
  | l + 2 => S.κ ^ 2 / (S.κ ^ 2 - 1) * (surfaceJ (l + 1) - S.surfaceK (l + 2))

lemma surfaceJ_one : S.surfaceJ 1 = S.R ^ 2 * S.Ixz := rfl

/-- The first two surface integrals differ by half the quadrupole factor. -/
lemma two_mul_surfaceJ_sub : 2 * (S.surfaceJ 1 - S.surfaceJ 2) = S.quadrupoleFactor := by
  have hκ := S.κ_sq_sub_one_ne_zero
  simp only [surfaceJ, surfaceK, quadrupoleFactor, R_sq_mul_Ixz, Ix]
  push_cast
  field_simp
  ring

end Spheroid

end ColdAtoms
