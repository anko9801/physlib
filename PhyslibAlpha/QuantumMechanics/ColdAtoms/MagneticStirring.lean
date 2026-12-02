/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarMagnetostriction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Magnetic stirring of a dipolar condensate

A rotating tilted polarization drives the quadrupole and tilt modes of a Thomas–Fermi cloud.

## i. Overview

For a polarization tilted by `θ` and rotating at `Ω` about the trap axis, the dipolar kernel
splits exactly into a static axisymmetric part of strength `ε̄ = ε_dd P₂(cos θ)`, a part rotating
at `Ω` that tilts the cloud, and a part rotating at `2 Ω` that acts as a rotating elliptic trap.

The static part fixes the equilibrium spheroid, recorded as an `Equilibrium`: a `Spheroid`
together with the trap, the Thomas–Fermi relation `g n₀ = m ω₀² R² / 2` and the radial
balance `ω⊥² = ω₀² (1 - ε̄ + (3/2) ε̄ R² I_xz)`. All mode frequencies are then elementary in the
shape factors of the spheroid. The `m = l` surface modes follow from the surface integrals `j_l`;
`l = 1` is the Kohn mode and `l = 2` the quadrupole mode
`ω_Q² = 2 ω⊥² - (3/2) ε̄ ω₀² Q(κ)`. The `2 Ω` part evaluated on the equilibrium density is the
elliptic trap of `DipolarMagnetostriction`, and the quadrupole mode responds to it as a forced
oscillator resonant at `Ω = ω_Q / 2`. The `Ω` part creates an `x z` potential; the tilt mode it
drives is stiffer than the radial trap and is never resonant.

## ii. Key results

- `kernel_decomposition` splits the rotating dipolar kernel into its `m = 0, 1, 2` parts.
- `Equilibrium.surfaceSq_eq_sub` gives every `m = l` surface mode, with
  `Equilibrium.surfaceSq_one` (Kohn) and `Equilibrium.surfaceSq_two` (quadrupole).
- `Equilibrium.quadrupoleSq_eq` gives `ω_Q² = 2 ω⊥² - (3 / 2) ε̄ ω₀² Q(κ)`.
- `Equilibrium.drivingEllipticity_eq` gives the drive `3 ε_dd sin² θ A(κ) ω₀² / (4 ω⊥²)`.
- `forced_response` and `resonance_iff` give the linear response and its resonance.
- `Equilibrium.tiltSq_eq` gives the tilt-mode frequency and `Equilibrium.drivenTilt_eq` the
  driven tilt angle.

## iii. Table of contents

- A. Decomposition of the rotating kernel
- B. The dipolar equilibrium
- C. Surface and quadrupole modes
- D. Drive and linear response
- E. Tilt

## iv. References

- D. H. J. O'Dell, S. Giovanazzi and C. Eberlein, *Exact hydrodynamics of a trapped dipolar
  Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevLett.92.250401
- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*. https://doi.org/10.1103/PhysRevLett.86.377
- S. B. Prasad, T. Bland, B. C. Mulkerin, N. G. Parker and A. M. Martin, *Vortex lattice
  formation in dipolar Bose–Einstein condensates via rotation of the polarization*.
  https://doi.org/10.1103/PhysRevA.100.023625
- L. Klaus et al., *Observation of vortices and vortex stripes in a dipolar condensate*.
  https://doi.org/10.1038/s41567-022-01793-8
-/

@[expose] public noncomputable section

namespace ColdAtoms.MagneticStirring

open Real

/-! ## A. Decomposition of the rotating kernel -/

/-- The lowering combination of a unit wave vector, rotated by `e^{iφ}`. -/
lemma re_lower_mul_exp (kx ky φ : ℝ) :
    ((kx - Complex.I * ky) * Complex.exp (Complex.I * φ)).re = kx * cos φ + ky * sin φ := by
  rw [show Complex.I * φ = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma re_lower_sq_mul_exp' (kx ky ψ : ℝ) :
    ((kx - Complex.I * ky) ^ 2 * Complex.exp (Complex.I * ψ)).re =
      (kx ^ 2 - ky ^ 2) * cos ψ + 2 * kx * ky * sin ψ := by
  rw [show Complex.I * ψ = (ψ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

/-- The squared lowering combination, rotated by `e^{2iφ}`. -/
lemma re_lower_sq_mul_exp (kx ky φ : ℝ) :
    ((kx - Complex.I * ky) ^ 2 * Complex.exp (Complex.I * (2 * φ))).re =
      (kx ^ 2 - ky ^ 2) * cos (2 * φ) + 2 * kx * ky * sin (2 * φ) := by
  have := re_lower_sq_mul_exp' kx ky (2 * φ)
  push_cast at this
  exact this

/-- The dipolar kernel `(n̂ · k̂)² - 1/3` of the polarization `(sin θ cos φ, sin θ sin φ, cos θ)`
splits exactly into a static axisymmetric part of strength `P₂(cos θ)`, a part rotating with
`φ`, and a part rotating with `2 φ`. -/
lemma kernel_decomposition {kx ky kz : ℝ} (hk : kx ^ 2 + ky ^ 2 + kz ^ 2 = 1) (θ φ : ℝ) :
    (sin θ * cos φ * kx + sin θ * sin φ * ky + cos θ * kz) ^ 2 - 1 / 3 =
      (3 * cos θ ^ 2 - 1) / 2 * (kz ^ 2 - 1 / 3) +
      sin (2 * θ) * kz * ((kx - Complex.I * ky) * Complex.exp (Complex.I * φ)).re +
      sin θ ^ 2 / 2 *
        ((kx - Complex.I * ky) ^ 2 * Complex.exp (Complex.I * (2 * φ))).re := by
  rw [re_lower_mul_exp, re_lower_sq_mul_exp, sin_two_mul, cos_two_mul, sin_two_mul]
  have hφ := sin_sq_add_cos_sq φ
  have hθ := sin_sq_add_cos_sq θ
  linear_combination (sin θ ^ 2 / 2) * hk + ((1 - kz ^ 2) / 2) * hθ +
    (sin θ ^ 2 * ky ^ 2) * hφ

/-! ## B. The dipolar equilibrium -/

/-- A Thomas–Fermi spheroid in equilibrium in a radial trap of frequency `ω⊥`, for atoms of mass
`m`, contact coupling `g`, central density `n₀`, and polarization tilted by `θ` with relative
dipolar strength `ε_dd`. The static dipolar strength is `ε̄ = ε_dd P₂(cos θ)`. -/
structure Equilibrium extends Spheroid where
  /-- The atomic mass. -/
  m : ℝ
  /-- The contact coupling. -/
  g : ℝ
  /-- The central density. -/
  n₀ : ℝ
  /-- The relative dipolar strength `ε_dd`. -/
  εdd : ℝ
  /-- The tilt of the polarization from the trap axis. -/
  θ : ℝ
  /-- The radial trap frequency `ω⊥`. -/
  ω : ℝ
  /-- The Thomas–Fermi frequency `ω₀`, with `ω₀² = 2 g n₀ / (m R²)`. -/
  ω₀ : ℝ
  m_pos : 0 < m
  ω_pos : 0 < ω
  thomasFermi : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2
  radialBalance : ω ^ 2 = ω₀ ^ 2 * (1 - εdd * ((3 * cos θ ^ 2 - 1) / 2) +
    3 / 2 * (εdd * ((3 * cos θ ^ 2 - 1) / 2)) * R ^ 2 * (-f / (R ^ 2 - Rz ^ 2)))

namespace Equilibrium

variable (E : Equilibrium)

/-- The static dipolar strength `ε̄ = ε_dd P₂(cos θ)`. -/
def εbar : ℝ := E.εdd * ((3 * cos E.θ ^ 2 - 1) / 2)

/-- The radial balance in terms of the index integral `I_xz`. -/
lemma radialBalance' :
    E.ω ^ 2 = E.ω₀ ^ 2 * (1 - E.εbar + 3 / 2 * E.εbar * E.R ^ 2 * E.Ixz) :=
  E.radialBalance

/-- The radial balance in terms of the aspect ratio. -/
lemma radialBalance_κ :
    E.ω ^ 2 = E.ω₀ ^ 2 *
      (1 - E.εbar - 3 / 2 * E.εbar * (E.κ ^ 2 * E.f / (E.κ ^ 2 - 1))) := by
  rw [E.radialBalance', mul_assoc (3 / 2 * E.εbar), E.R_sq_mul_Ixz]
  ring

/-! ## C. Surface and quadrupole modes -/

/-- Squared frequency `l ω₀² (1 - d_l)` of the `m = l` surface mode, with the dipolar eigenvalue
`d_l = ε̄ (1 - (3/2) j_l)` on `(x + i y)^l`. -/
def surfaceSq (l : ℕ) : ℝ := l * E.ω₀ ^ 2 * (1 - E.εbar * (1 - 3 / 2 * E.surfaceJ l))

/-- At equilibrium every surface mode is `l ω⊥² - (3/2) l ε̄ ω₀² (j₁ - j_l)`. -/
lemma surfaceSq_eq_sub (l : ℕ) :
    E.surfaceSq l =
      l * E.ω ^ 2 - 3 / 2 * l * E.εbar * E.ω₀ ^ 2 * (E.surfaceJ 1 - E.surfaceJ l) := by
  rw [surfaceSq, E.radialBalance', Spheroid.surfaceJ_one]
  ring

/-- **Kohn mode.** The `l = 1` surface mode oscillates at the radial trap frequency. -/
lemma surfaceSq_one : E.surfaceSq 1 = E.ω ^ 2 := by
  rw [surfaceSq_eq_sub]; push_cast; ring

/-- Squared frequency of the `m = 2` scaling mode, before the equilibrium is used. -/
def quadrupoleSq : ℝ :=
  E.ω ^ 2 + E.ω₀ ^ 2 * (1 - E.εbar - 3 / 2 * E.εbar * E.R ^ 2 * E.Ixz +
    3 * E.εbar * E.R ^ 4 * E.Ixxz)

/-- **Quadrupole frequency.** `ω_Q² = 2 ω⊥² - (3/2) ε̄ ω₀² Q(κ)`. -/
lemma quadrupoleSq_eq :
    E.quadrupoleSq = 2 * E.ω ^ 2 - 3 / 2 * E.εbar * E.ω₀ ^ 2 * E.quadrupoleFactor := by
  rw [quadrupoleSq, Spheroid.quadrupoleFactor_eq, E.radialBalance']
  ring

/-- **Quadrupole mode.** The `l = 2` surface mode is the scaling quadrupole mode. -/
lemma surfaceSq_two : E.surfaceSq 2 = E.quadrupoleSq := by
  rw [surfaceSq_eq_sub, quadrupoleSq_eq, ← Spheroid.two_mul_surfaceJ_sub]
  push_cast
  ring

/-! ## D. Drive and linear response -/

/-- Ellipticity `3 ε_dd sin² θ A(κ) ω₀² / (4 ω⊥²)` of the rotating trap equivalent to the
`m = 2` part of the dipolar kernel. -/
def drivingEllipticity : ℝ :=
  3 / 4 * E.εdd * sin E.θ ^ 2 * E.anisotropy * (E.ω₀ ^ 2 / E.ω ^ 2)

/-- The `m = 2` part acting on the equilibrium density is the elliptic trap of a polarization
`(sin θ, 0, cos θ)` in the co-rotating frame. -/
lemma drivingEllipticity_eq :
    DipolarMagnetostriction.ellipticity E.toSpheroid E.m E.ω (3 * E.g * E.εdd) E.n₀
      (sin E.θ) (cos E.θ) = E.drivingEllipticity := by
  rw [DipolarMagnetostriction.ellipticity_eq E.toSpheroid E.m_pos.ne' E.ω_pos.ne' E.thomasFermi,
    drivingEllipticity]
  ring

end Equilibrium

/-- The response of the quadrupole mode to a pattern rotating at `2 Ω`: the amplitude
`F / (ω_Q² - 4 Ω²)` solves `η'' = -ω_Q² η + F cos (2 Ω t)`. -/
lemma forced_response {ωQ Ω F : ℝ} (h : ωQ ^ 2 - 4 * Ω ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => -(2 * Ω) * (F / (ωQ ^ 2 - 4 * Ω ^ 2)) * sin (2 * Ω * s))
      (-ωQ ^ 2 * (F / (ωQ ^ 2 - 4 * Ω ^ 2) * cos (2 * Ω * t)) + F * cos (2 * Ω * t)) t ∧
    HasDerivAt (fun s => F / (ωQ ^ 2 - 4 * Ω ^ 2) * cos (2 * Ω * s))
      (-(2 * Ω) * (F / (ωQ ^ 2 - 4 * Ω ^ 2)) * sin (2 * Ω * t)) t := by
  have hlin : HasDerivAt (fun s => 2 * Ω * s) (2 * Ω) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Ω)
  constructor
  · have h1 := ((hasDerivAt_sin _).comp t hlin).const_mul (-(2 * Ω) * (F / (ωQ ^ 2 - 4 * Ω ^ 2)))
    simp only [Function.comp_def] at h1
    convert h1 using 1
    field_simp
    ring
  · have h1 := ((hasDerivAt_cos _).comp t hlin).const_mul (F / (ωQ ^ 2 - 4 * Ω ^ 2))
    simp only [Function.comp_def] at h1
    convert h1 using 1
    ring

/-- The relative deformation `(R_x - R_y) / R = 2 ε_dr ω⊥² / (ω_Q² - 4 Ω²)`, twice the response
amplitude of `η = (R_x - R_y) / 2` to the drive `ε_dr ω⊥² R`. -/
def deformation (εdr ω ωQ Ω : ℝ) : ℝ := 2 * εdr * ω ^ 2 / (ωQ ^ 2 - 4 * Ω ^ 2)

lemma deformation_eq {R : ℝ} (hR : R ≠ 0) (εdr ω ωQ Ω : ℝ) :
    deformation εdr ω ωQ Ω = 2 * (εdr * ω ^ 2 * R / (ωQ ^ 2 - 4 * Ω ^ 2)) / R := by
  rw [deformation]
  field_simp

/-- The response is resonant at half the quadrupole frequency. -/
lemma resonance_iff {ωQ Ω : ℝ} (hωQ : 0 ≤ ωQ) (hΩ : 0 ≤ Ω) :
    ωQ ^ 2 - 4 * Ω ^ 2 = 0 ↔ Ω = ωQ / 2 := by
  constructor
  · intro h
    have : (2 * Ω) ^ 2 = ωQ ^ 2 := by linarith
    have := (pow_left_inj₀ (by positivity) hωQ two_ne_zero).1 this
    linarith
  · intro h; rw [h]; ring

/-- The resonance `ω_Q / 2 = (ω⊥ / √2) √(1 - (3/4) ε̄ (ω₀² / ω⊥²) Q)`. -/
lemma resonance_eq {ω ω₀ ε Q : ℝ} (hω : 0 < ω) :
    √(2 * ω ^ 2 - 3 / 2 * ε * ω₀ ^ 2 * Q) / 2 =
      ω / √2 * √(1 - 3 / 4 * ε * (ω₀ ^ 2 / ω ^ 2) * Q) := by
  have h : 2 * ω ^ 2 - 3 / 2 * ε * ω₀ ^ 2 * Q =
      (2 * ω ^ 2) * (1 - 3 / 4 * ε * (ω₀ ^ 2 / ω ^ 2) * Q) := by
    field_simp; ring
  rw [h, sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq hω.le]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ## E. Tilt -/

namespace Equilibrium

variable (E : Equilibrium)

/-- The bracket of the dipolar potential induced by tilting the spheroid by a small angle. -/
def tiltBracket : ℝ := 2 / (3 * E.Rz ^ 2) + 1 / (3 * E.R ^ 2) + 5 * E.f / (2 * E.D)

/-- Squared frequency of the tilt mode in the aspect ratio. -/
def tiltSq : ℝ :=
  E.ω₀ ^ 2 * (1 + E.κ ^ 2) * (1 + E.εbar * (2 * E.κ ^ 2 + 1) / (E.κ ^ 2 - 1) +
    15 * E.εbar / 2 * (E.κ ^ 2 * E.f / (E.κ ^ 2 - 1) ^ 2))

/-- **Tilt mode.** With `C̄ = 3 g ε̄` and `Λ = 1/R² + 1/R_z²`, the tilt equation
`ν'' = -(2 n₀ Λ / m) (g ν + δΦ_xz)` with `δΦ_xz = C̄ R² R_z² B ν / D` oscillates at `tiltSq`. -/
lemma tiltSq_eq :
    2 * E.n₀ * (1 / E.R ^ 2 + 1 / E.Rz ^ 2) / E.m *
        (E.g + 3 * E.g * E.εbar * E.R ^ 2 * E.Rz ^ 2 * E.tiltBracket / E.D) = E.tiltSq := by
  have hm := E.m_pos.ne'; have hR := E.R_ne_zero; have hRz := E.Rz_ne_zero
  have hD : E.R ^ 2 - E.Rz ^ 2 ≠ 0 := E.D_ne_zero
  have hgn : E.g * E.n₀ / E.m = E.ω₀ ^ 2 * E.R ^ 2 / 2 := by rw [E.thomasFermi]; field_simp
  have e : 2 * E.n₀ * (1 / E.R ^ 2 + 1 / E.Rz ^ 2) / E.m *
      (E.g + 3 * E.g * E.εbar * E.R ^ 2 * E.Rz ^ 2 * E.tiltBracket / E.D) =
      2 * (E.g * E.n₀ / E.m) * (1 / E.R ^ 2 + 1 / E.Rz ^ 2) *
        (1 + 3 * E.εbar * E.R ^ 2 * E.Rz ^ 2 * E.tiltBracket / E.D) := by
    field_simp
  rw [e, hgn]
  simp only [tiltSq, tiltBracket, Spheroid.κ_sq, Spheroid.D]
  field_simp
  ring

/-- Without dipolar interaction the tilt mode is at `√(ω₀² + ω₀² R² / R_z²)`. -/
lemma tiltSq_of_εbar_eq_zero (h : E.εbar = 0) :
    E.tiltSq = E.ω₀ ^ 2 + E.ω₀ ^ 2 * E.R ^ 2 / E.Rz ^ 2 := by
  rw [tiltSq, h, Spheroid.κ_sq]
  ring

/-- **Driven tilt.** A steady tilt `ν` of the density, `-Ω² ν = -ω_xz² ν - (2 n₀ Λ / m) K₁`
with `K₁ = 3 g ε_dd n₀ sin 2θ f / D`, turns the principal axes by the angle `ϑ` with
`ν = -2 n₀ ϑ D / (R² R_z²)`. -/
lemma drivenTilt_eq {ωxz Ω ν ϑ : ℝ} (hn : E.n₀ ≠ 0) (hΩ : ωxz ^ 2 - Ω ^ 2 ≠ 0)
    (hsteady : -Ω ^ 2 * ν = -ωxz ^ 2 * ν - 2 * E.n₀ * (1 / E.R ^ 2 + 1 / E.Rz ^ 2) / E.m *
      (3 * E.g * E.εdd * E.n₀ * sin (2 * E.θ) * E.f / E.D))
    (hν : ν = -2 * E.n₀ * ϑ * E.D / (E.R ^ 2 * E.Rz ^ 2)) :
    ϑ = 3 / 2 * E.εdd * sin (2 * E.θ) *
      (E.f * E.κ ^ 2 * (1 + E.κ ^ 2) / (E.κ ^ 2 - 1) ^ 2) * (E.ω₀ ^ 2 / (ωxz ^ 2 - Ω ^ 2)) := by
  have hm := E.m_pos.ne'; have hR := E.R_ne_zero; have hRz := E.Rz_ne_zero
  have hD : E.R ^ 2 - E.Rz ^ 2 ≠ 0 := E.D_ne_zero
  have hg : E.g = E.m * E.ω₀ ^ 2 * E.R ^ 2 / (2 * E.n₀) := by
    have := E.thomasFermi; field_simp; linarith
  subst hν
  rw [hg] at hsteady
  simp only [Spheroid.κ_sq, Spheroid.D] at hsteady ⊢
  field_simp at hsteady ⊢
  linear_combination (-1) * hsteady

end Equilibrium

end ColdAtoms.MagneticStirring
