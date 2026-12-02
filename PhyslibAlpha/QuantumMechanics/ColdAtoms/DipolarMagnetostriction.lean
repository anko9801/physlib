/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpheroid
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingFieldSpin

/-!
# Magnetostriction of a dipolar condensate with tilted polarization

A tilted polarization stretches a Thomas–Fermi cloud along its in-plane projection.

## i. Overview

A cloud polarized along `(sin θ', 0, cos θ')` feels the dipolar potential
`Φ_dd = -C_dd (n̂ᵢ n̂ⱼ ∂ᵢ ∂ⱼ φ + n / 3)`, where `φ` is the quartic potential of the Thomas–Fermi
spheroid. The difference of its `x²` and `y²` coefficients is
`-C_dd n₀ A(κ) sin² θ' / (2 R²)` with the anisotropy factor `A(κ) = 2 R² I_xx`. With
`C_dd = 3 g ε_dd` and `ω₀` defined by `g n₀ = m ω₀² R² / 2` this is an effective trap
ellipticity `3 ε_dd A(κ) sin² θ' ω₀² / (4 ω⊥²)` for a radial trap frequency `ω⊥`, to first order
in the drive. Without dipolar interaction `ω₀ = ω⊥`.

The polarization angle of a saturated spin in a field rotating at `Ω` depends on the sense of
rotation. To first order in `Ω / ω_L` the ellipticities for the two senses differ by the
relative amount `4 (Ω / ω_L) cos θ`, independently of `ε_dd` and of the aspect ratio.

## ii. Key results

- `potential_x_sub_potential_y` gives the in-plane anisotropy of the tilted dipolar potential.
- `sq_freqY_sub_sq_freqX` and `ellipticity_eq` give the effective ellipticity.
- `hasDerivAt_ellipticity_asymmetry` gives the relative rotation-sense asymmetry
  `4 (Ω / ω_L) cos θ`.

## iii. Table of contents

- A. Tilted polarization
- B. Effective ellipticity
- C. Dependence on the sense of rotation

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

variable (S : Spheroid)

/-! ## A. Tilted polarization -/

/-- Dipolar mean-field potential for the polarization `(sin θ', 0, cos θ')`, with
`s = sin θ'`, `c = cos θ'` and coupling `C_dd`. -/
def potential (C n₀ s c x y z : ℝ) : ℝ :=
  -C * (s ^ 2 * S.φxx n₀ x y z + c ^ 2 * S.φzz n₀ x y z + 2 * s * c * S.φxz n₀ x z +
    S.density n₀ x y z / 3)

/-- Coefficient of `x²` in the dipolar potential. -/
def quadX (C n₀ s c : ℝ) : ℝ :=
  -C * (12 * S.a₃ n₀ * s ^ 2 + 2 * S.a₄ n₀ * c ^ 2 - n₀ / (3 * S.R ^ 2))

/-- Coefficient of `y²` in the dipolar potential. -/
def quadY (C n₀ s c : ℝ) : ℝ :=
  -C * (4 * S.a₃ n₀ * s ^ 2 + 2 * S.a₄ n₀ * c ^ 2 - n₀ / (3 * S.R ^ 2))

lemma potential_x (C n₀ s c t : ℝ) :
    potential S C n₀ s c t 0 0 = potential S C n₀ s c 0 0 0 + quadX S C n₀ s c * t ^ 2 := by
  simp only [potential, quadX, Spheroid.φxx, Spheroid.φzz, Spheroid.φxz, Spheroid.density]
  ring

lemma potential_y (C n₀ s c t : ℝ) :
    potential S C n₀ s c 0 t 0 = potential S C n₀ s c 0 0 0 + quadY S C n₀ s c * t ^ 2 := by
  simp only [potential, quadY, Spheroid.φxx, Spheroid.φzz, Spheroid.φxz, Spheroid.density]
  ring

/-- Along the two in-plane axes the dipolar potential differs by
`-C_dd n₀ A(κ) s² t² / (2 R²)`. -/
lemma potential_x_sub_potential_y (C n₀ s c t : ℝ) :
    potential S C n₀ s c t 0 0 - potential S C n₀ s c 0 t 0 =
      -(C * n₀ * S.anisotropy * s ^ 2 * t ^ 2 / (2 * S.R ^ 2)) := by
  have := S.R_ne_zero
  rw [potential_x S C n₀ s c t, potential_y S C n₀ s c t]
  simp only [quadX, quadY, Spheroid.a₃, Spheroid.anisotropy]
  field_simp
  ring

/-! ## B. Effective ellipticity -/

/-- Squared effective trap frequency along `x` for mass `m` and radial trap frequency `ω⊥`. -/
def sqFreqX (m ω C n₀ s c : ℝ) : ℝ := ω ^ 2 + 2 / m * quadX S C n₀ s c

/-- Squared effective trap frequency along `y`. -/
def sqFreqY (m ω C n₀ s c : ℝ) : ℝ := ω ^ 2 + 2 / m * quadY S C n₀ s c

/-- With `C_dd = 3 g ε_dd` and the Thomas–Fermi relation `g n₀ = m ω₀² R² / 2`, the trap
becomes elliptic in proportion to `ε_dd A(κ) sin² θ'`. Without dipolar interaction `ω₀` is the
radial trap frequency. -/
lemma sq_freqY_sub_sq_freqX {m ω ω₀ g ε n₀ s c : ℝ} (hm : m ≠ 0)
    (hTF : g * n₀ = m * ω₀ ^ 2 * S.R ^ 2 / 2) :
    sqFreqY S m ω (3 * g * ε) n₀ s c - sqFreqX S m ω (3 * g * ε) n₀ s c =
      3 / 2 * ε * ω₀ ^ 2 * S.anisotropy * s ^ 2 := by
  have := S.R_ne_zero
  have hg : g * n₀ / (m * S.R ^ 2) = ω₀ ^ 2 / 2 := by rw [hTF]; field_simp
  have e : sqFreqY S m ω (3 * g * ε) n₀ s c - sqFreqX S m ω (3 * g * ε) n₀ s c =
      3 * ε * (g * n₀ / (m * S.R ^ 2)) * S.anisotropy * s ^ 2 := by
    simp only [sqFreqX, sqFreqY, quadX, quadY, Spheroid.a₃, Spheroid.anisotropy]
    field_simp
    ring
  rw [e, hg]
  ring

/-- Ellipticity of the effective trap, normalized by the unperturbed `2 ω⊥²`, which is its
value to first order in the drive. -/
def ellipticity (m ω C n₀ s c : ℝ) : ℝ :=
  (sqFreqY S m ω C n₀ s c - sqFreqX S m ω C n₀ s c) / (2 * ω ^ 2)

/-- The effective ellipticity `3 ε_dd A(κ) sin² θ' ω₀² / (4 ω⊥²)`. -/
lemma ellipticity_eq {m ω ω₀ g ε n₀ s c : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (hTF : g * n₀ = m * ω₀ ^ 2 * S.R ^ 2 / 2) :
    ellipticity S m ω (3 * g * ε) n₀ s c =
      3 / 4 * ε * S.anisotropy * s ^ 2 * (ω₀ ^ 2 / ω ^ 2) := by
  rw [ellipticity, sq_freqY_sub_sq_freqX S hm hTF]
  field_simp
  ring

/-! ## C. Dependence on the sense of rotation -/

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
