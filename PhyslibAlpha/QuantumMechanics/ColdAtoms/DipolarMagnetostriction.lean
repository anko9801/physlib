/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingFieldSpin

/-!
# Magnetostriction of a dipolar condensate with tilted polarization

A tilted polarization stretches a Thomas–Fermi cloud along its in-plane projection.

## i. Overview

For the axially symmetric Thomas–Fermi density
`n = n₀ (1 - ρ² / R² - z² / R_z²)` the potential `φ` with `∇² φ = -n` is a quartic polynomial
inside the cloud. Its coefficients are fixed by the Poisson equation and by the known dipolar
potential of a cloud polarized along `z`. The shape function `f(κ)` of the aspect ratio
`κ = R / R_z` enters only through that potential and is kept as a parameter here.

The dipolar potential of a polarization `(sin θ', 0, cos θ')` is
`Φ_dd = -C_dd (n̂ᵢ n̂ⱼ ∂ᵢ ∂ⱼ φ + n / 3)`. The difference of its `x²` and `y²` coefficients is
`-C_dd n₀ A(κ) sin² θ' / (2 R²)` with `A(κ) = 1 + κ² f / (2 (κ² - 1))`. With
`C_dd = 3 g ε_dd` and `ω₀` defined by `g n₀ = m ω₀² R² / 2` this is an effective trap
ellipticity `3 ε_dd A(κ) sin² θ' ω₀² / (4 ω⊥²)` for a radial trap frequency `ω⊥`, to first order
in the drive. Without dipolar interaction `ω₀ = ω⊥`.

The polarization angle of a saturated spin in a field rotating at `Ω` depends on the sense of
rotation. To first order in `Ω / ω_L` the ellipticities for the two senses differ by the
relative amount `4 (Ω / ω_L) cos θ`, independently of `ε_dd` and of the aspect ratio.

## ii. Key results

- `poisson` verifies the Poisson equation for the quartic potential.
- `zz_potential` reproduces the dipolar potential of a cloud polarized along `z`.
- `potential_x_sub_potential_y` gives the in-plane anisotropy of the tilted dipolar potential.
- `sq_freqY_sub_sq_freqX` and `ellipticity_eq` give the effective ellipticity.
- `hasDerivAt_ellipticity_asymmetry` gives the relative rotation-sense asymmetry
  `4 (Ω / ω_L) cos θ`.

## iii. Table of contents

- A. The potential of the Thomas–Fermi density
- B. Tilted polarization
- C. Effective ellipticity
- D. Dependence on the sense of rotation

## iv. References

- D. H. J. O'Dell, S. Giovanazzi and C. Eberlein, *Exact hydrodynamics of a trapped dipolar
  Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevLett.92.250401
- C. Eberlein, S. Giovanazzi and D. H. J. O'Dell, *Exact solution of the Thomas–Fermi equation
  for a trapped Bose–Einstein condensate with dipole-dipole interactions*.
  https://doi.org/10.1103/PhysRevA.71.033618
- S. B. Prasad, B. C. Mulkerin and A. M. Martin, *Arbitrary-angle rotation of the polarization of
  a dipolar Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevA.103.033322
- L. Klaus et al., *Observation of vortices and vortex stripes in a dipolar condensate*.
  https://doi.org/10.1038/s41567-022-01793-8
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarMagnetostriction

open Real Filter RotatingFieldSpin
open scoped Topology

/-! ## A. The potential of the Thomas–Fermi density -/

/-- Thomas–Fermi density with central value `n₀` and radii `R`, `R_z`. -/
def density (n₀ R Rz x y z : ℝ) : ℝ := n₀ * (1 - (x ^ 2 + y ^ 2) / R ^ 2 - z ^ 2 / Rz ^ 2)

/-- Coefficient of `ρ²` in the potential `φ`. -/
def a₁ (n₀ f : ℝ) : ℝ := -(n₀ / 12) * (2 + f)

/-- Coefficient of `z²` in the potential `φ`. -/
def a₂ (n₀ f : ℝ) : ℝ := -(n₀ / 6) * (1 - f)

/-- Coefficient of `ρ⁴` in the potential `φ`. -/
def a₃ (n₀ R Rz f : ℝ) : ℝ := n₀ / 16 * (1 / R ^ 2 + f / (2 * (R ^ 2 - Rz ^ 2)))

/-- Coefficient of `ρ² z²` in the potential `φ`. -/
def a₄ (n₀ R Rz f : ℝ) : ℝ := -(n₀ * f) / (4 * (R ^ 2 - Rz ^ 2))

/-- Coefficient of `z⁴` in the potential `φ`. -/
def a₅ (n₀ R Rz f : ℝ) : ℝ := n₀ / 12 * (1 / Rz ^ 2 + f / (R ^ 2 - Rz ^ 2))

/-- `∂ₓ² φ` of `φ = a₀ + a₁ ρ² + a₂ z² + a₃ ρ⁴ + a₄ ρ² z² + a₅ z⁴`. -/
def φxx (n₀ R Rz f x y z : ℝ) : ℝ :=
  2 * a₁ n₀ f + 12 * a₃ n₀ R Rz f * x ^ 2 + 4 * a₃ n₀ R Rz f * y ^ 2 + 2 * a₄ n₀ R Rz f * z ^ 2

/-- `∂ᵧ² φ`. -/
def φyy (n₀ R Rz f x y z : ℝ) : ℝ :=
  2 * a₁ n₀ f + 4 * a₃ n₀ R Rz f * x ^ 2 + 12 * a₃ n₀ R Rz f * y ^ 2 + 2 * a₄ n₀ R Rz f * z ^ 2

/-- `∂_z² φ`. -/
def φzz (n₀ R Rz f x y z : ℝ) : ℝ :=
  2 * a₂ n₀ f + 2 * a₄ n₀ R Rz f * (x ^ 2 + y ^ 2) + 12 * a₅ n₀ R Rz f * z ^ 2

/-- `∂ₓ ∂_z φ`. -/
def φxz (n₀ R Rz f x z : ℝ) : ℝ := 4 * a₄ n₀ R Rz f * x * z

/-- `∂ᵧ ∂_z φ`. -/
def φyz (n₀ R Rz f y z : ℝ) : ℝ := 4 * a₄ n₀ R Rz f * y * z

/-- The quartic potential solves `∇² φ = -n` inside the cloud. -/
lemma poisson {R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (n₀ f x y z : ℝ) :
    φxx n₀ R Rz f x y z + φyy n₀ R Rz f x y z + φzz n₀ R Rz f x y z =
      -density n₀ R Rz x y z := by
  simp only [φxx, φyy, φzz, a₁, a₂, a₃, a₄, a₅, density]
  field_simp
  ring

/-- The coefficients reproduce the dipolar potential of a cloud polarized along `z`
(O'Dell, Giovanazzi and Eberlein). -/
lemma zz_potential {R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (n₀ f x y z : ℝ) :
    -(φzz n₀ R Rz f x y z + density n₀ R Rz x y z / 3) =
      n₀ / 3 * ((x ^ 2 + y ^ 2) / R ^ 2 - 2 * z ^ 2 / Rz ^ 2 -
        f * (1 - 3 / 2 * ((x ^ 2 + y ^ 2 - 2 * z ^ 2) / (R ^ 2 - Rz ^ 2)))) := by
  simp only [φzz, a₂, a₄, a₅, density]
  field_simp
  ring

/-! ## B. Tilted polarization -/

/-- Dipolar mean-field potential for the polarization `(sin θ', 0, cos θ')`, with
`s = sin θ'`, `c = cos θ'` and coupling `C_dd`. -/
def potential (C n₀ R Rz f s c x y z : ℝ) : ℝ :=
  -C * (s ^ 2 * φxx n₀ R Rz f x y z + c ^ 2 * φzz n₀ R Rz f x y z +
    2 * s * c * φxz n₀ R Rz f x z + density n₀ R Rz x y z / 3)

/-- Along the two in-plane axes the dipolar potential differs by `-8 C a₃ s² t²`. -/
lemma potential_x_sub_potential_y (C n₀ R Rz f s c t : ℝ) :
    potential C n₀ R Rz f s c t 0 0 - potential C n₀ R Rz f s c 0 t 0 =
      -8 * C * a₃ n₀ R Rz f * s ^ 2 * t ^ 2 := by
  simp only [potential, φxx, φzz, φxz, density]
  ring

/-- The in-plane anisotropy factor of the aspect ratio `κ = R / R_z`. -/
def anisotropy (f κ : ℝ) : ℝ := 1 + κ ^ 2 * f / (2 * (κ ^ 2 - 1))

/-- The anisotropy coefficient in terms of the aspect ratio. -/
lemma a₃_eq_anisotropy {R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (n₀ f : ℝ) :
    8 * a₃ n₀ R Rz f = n₀ / (2 * R ^ 2) * anisotropy f (R / Rz) := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  simp only [a₃, anisotropy]
  field_simp
  ring

/-! ## C. Effective ellipticity -/

/-- Coefficient of `x²` in the dipolar potential. -/
def quadX (C n₀ R Rz f s c : ℝ) : ℝ :=
  -C * (12 * a₃ n₀ R Rz f * s ^ 2 + 2 * a₄ n₀ R Rz f * c ^ 2 - n₀ / (3 * R ^ 2))

/-- Coefficient of `y²` in the dipolar potential. -/
def quadY (C n₀ R Rz f s c : ℝ) : ℝ :=
  -C * (4 * a₃ n₀ R Rz f * s ^ 2 + 2 * a₄ n₀ R Rz f * c ^ 2 - n₀ / (3 * R ^ 2))

lemma potential_x (C n₀ R Rz f s c t : ℝ) :
    potential C n₀ R Rz f s c t 0 0 =
      potential C n₀ R Rz f s c 0 0 0 + quadX C n₀ R Rz f s c * t ^ 2 := by
  simp only [potential, quadX, φxx, φzz, φxz, density]
  ring

lemma potential_y (C n₀ R Rz f s c t : ℝ) :
    potential C n₀ R Rz f s c 0 t 0 =
      potential C n₀ R Rz f s c 0 0 0 + quadY C n₀ R Rz f s c * t ^ 2 := by
  simp only [potential, quadY, φxx, φzz, φxz, density]
  ring

/-- Squared effective trap frequency along `x` for mass `m` and radial trap frequency `ω⊥`. -/
def sqFreqX (m ω C n₀ R Rz f s c : ℝ) : ℝ := ω ^ 2 + 2 / m * quadX C n₀ R Rz f s c

/-- Squared effective trap frequency along `y`. -/
def sqFreqY (m ω C n₀ R Rz f s c : ℝ) : ℝ := ω ^ 2 + 2 / m * quadY C n₀ R Rz f s c

/-- With `C_dd = 3 g ε_dd` and the Thomas–Fermi relation `g n₀ = m ω₀² R² / 2`, the trap
becomes elliptic in proportion to `ε_dd A(κ) sin² θ'`. Without dipolar interaction `ω₀` is the
radial trap frequency. -/
lemma sq_freqY_sub_sq_freqX {m ω ω₀ g ε n₀ R Rz f s c : ℝ} (hm : m ≠ 0) (hR : R ≠ 0)
    (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0) (hTF : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2) :
    sqFreqY m ω (3 * g * ε) n₀ R Rz f s c - sqFreqX m ω (3 * g * ε) n₀ R Rz f s c =
      3 / 2 * ε * ω₀ ^ 2 * anisotropy f (R / Rz) * s ^ 2 := by
  have h8 := a₃_eq_anisotropy hR hRz hD n₀ f
  have e : sqFreqY m ω (3 * g * ε) n₀ R Rz f s c - sqFreqX m ω (3 * g * ε) n₀ R Rz f s c =
      2 / m * (3 * g * ε) * (8 * a₃ n₀ R Rz f) * s ^ 2 := by
    simp only [sqFreqX, sqFreqY, quadX, quadY]; ring
  rw [e, h8]
  have hgn : g * n₀ / (m * R ^ 2) = ω₀ ^ 2 / 2 := by
    rw [hTF]; field_simp
  calc 2 / m * (3 * g * ε) * (n₀ / (2 * R ^ 2) * anisotropy f (R / Rz)) * s ^ 2
      = 3 * ε * (g * n₀ / (m * R ^ 2)) * anisotropy f (R / Rz) * s ^ 2 := by
        field_simp
    _ = _ := by rw [hgn]; ring

/-- Ellipticity of the effective trap, normalized by the unperturbed `2 ω⊥²`, which is its
value to first order in `ε_dd`. -/
def ellipticity (m ω C n₀ R Rz f s c : ℝ) : ℝ :=
  (sqFreqY m ω C n₀ R Rz f s c - sqFreqX m ω C n₀ R Rz f s c) / (2 * ω ^ 2)

/-- The effective ellipticity `3 ε_dd A(κ) sin² θ' ω₀² / (4 ω⊥²)`. -/
lemma ellipticity_eq {m ω ω₀ g ε n₀ R Rz f s c : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (hR : R ≠ 0)
    (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0) (hTF : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2) :
    ellipticity m ω (3 * g * ε) n₀ R Rz f s c =
      3 / 4 * ε * anisotropy f (R / Rz) * s ^ 2 * (ω₀ ^ 2 / ω ^ 2) := by
  rw [ellipticity, sq_freqY_sub_sq_freqX hm hR hRz hD hTF]
  field_simp
  ring

/-! ## D. Dependence on the sense of rotation -/

/-- `sin² θ'` of the polarization in a rotating field, as a function of `x = Ω / ω_L`. -/
def sinSqTilt (θ x : ℝ) : ℝ := 1 - polarCosOf θ x ^ 2

lemma sinSqTilt_zero (θ : ℝ) : sinSqTilt θ 0 = sin θ ^ 2 := by
  rw [sinSqTilt, polarCosOf_zero]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ

lemma hasDerivAt_sinSqTilt (θ : ℝ) :
    HasDerivAt (sinSqTilt θ) (2 * cos θ * sin θ ^ 2) 0 := by
  have h := ((hasDerivAt_polarCos θ).pow 2).const_sub 1
  convert h using 1
  · funext x
    simp [sinSqTilt]
  · rw [polarCosOf_zero]
    push_cast
    ring

/-- For an ellipticity proportional to `sin² θ'`, reversing the sense of rotation changes it
by the relative amount `4 (Ω / ω_L) cos θ` to first order. -/
lemma hasDerivAt_ellipticity_asymmetry {K θ : ℝ} (hK : K ≠ 0) (hs : sin θ ≠ 0) :
    HasDerivAt (fun x => (K * sinSqTilt θ x - K * sinSqTilt θ (-x)) / (K * sinSqTilt θ 0))
      (4 * cos θ) 0 := by
  have h := hasDerivAt_sinSqTilt θ
  have h' : HasDerivAt (sinSqTilt θ) (2 * cos θ * sin θ ^ 2) (-(0 : ℝ)) := by simpa using h
  have hneg : HasDerivAt (fun x => sinSqTilt θ (-x)) (-(2 * cos θ * sin θ ^ 2)) 0 := by
    have := h'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hd := ((h.const_mul K).sub (hneg.const_mul K)).div_const (K * sinSqTilt θ 0)
  convert hd using 1
  rw [sinSqTilt_zero]
  field_simp
  ring

end ColdAtoms.DipolarMagnetostriction
