/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarMagnetostriction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Magnetic stirring of a dipolar condensate

A rotating tilted polarization drives the quadrupole and tilt modes of a Thomas–Fermi cloud.

## i. Overview

For a polarization tilted by `θ` and rotating at `Ω` about the trap axis, the dipolar kernel
splits exactly into a static axisymmetric part of strength `ε̄ = ε_dd P₂(cos θ)`, a part rotating
at `Ω` that tilts the cloud, and a part rotating at `2 Ω` that acts as a rotating elliptic trap.

The static part fixes the equilibrium spheroid. Its quadrupole frequency follows in closed form
from the index integrals of the spheroid, which are elementary in the shape function `f(κ)`
of the aspect ratio. The `2 Ω` part, evaluated on the equilibrium density, is the elliptic trap
of `DipolarMagnetostriction`. Its response is that of a forced oscillator, resonant at
`Ω = ω_Q / 2`. The `Ω` part creates an `xz` potential; the tilt mode it drives is stiffer than
the radial trap and is never resonant.

Vortex nucleation is controlled by a dynamical instability whose growth rate rises as a square
root above the onset frequency. Sweeping the rotation at a constant rate then delays the
observed critical frequency by a `2/3` power of the sweep rate.

The dipolar potential of the polynomial density `(x + i y)^l` is again a polynomial. Its
eigenvalue under the dipolar operator is elementary in the shape function, through a two-term
recursion in `l`. This gives every `m = l` surface mode of the axisymmetric cloud in closed form.

With the tilting part included, the stationary density is a general quadratic form even in `y`
and the flow is `α x y + β y z`. Continuity gives two linear conditions; without tilt they reduce
to the irrotational quadrupole flow. The angular momentum of that flow, spread over vortices
each carrying on average `2/7` quanta per atom, bounds the number of vortices that enter.

The index integrals enter through their closed forms. Their relations to the integral
representation, the onset frequency, the growth-rate constant and the seed amplification are
inputs.

## ii. Key results

- `kernel_decomposition` splits the rotating dipolar kernel into its `m = 0, 1, 2` parts.
- `quadrupoleSq_eq` gives `ω_Q² = 2 ω⊥² - (3 / 2) ε̄ ω₀² Q(κ)`.
- `drivingEllipticity_eq` gives the drive `3 ε_dd sin² θ A(κ) ω₀² / (4 ω⊥²)`.
- `forced_response` and `resonance_iff` give the linear response and its resonance.
- `tiltSq_eq` gives the tilt-mode frequency and `drivenTilt_eq` the driven tilt angle.
- `integral_sqrt_growth` and `criticalFrequency_spec` give the `2/3` law of the delayed onset.
- `surfaceSq_eq_sub` gives every `m = l` surface mode through the recursion `surfaceJ`, with
  `surfaceSq_one` (Kohn) and `surfaceSq_two` (quadrupole) as checks.
- `advection_eq_zero_iff` and `bernoulli_kinetic` give the stationary equations with tilt.
- `vortex_average` and `vortex_number` estimate the number of nucleated vortices.
- `seed_amplification` estimates the amplification needed from the seed.

## iii. Table of contents

- A. Decomposition of the rotating kernel
- B. Equilibrium and quadrupole frequency
- C. Drive and linear response
- D. Tilt
- E. Delayed onset under a sweep
- F. Surface modes
- G. Tilted stationary states and the vortex budget

## iv. References

- D. H. J. O'Dell, S. Giovanazzi and C. Eberlein, *Exact hydrodynamics of a trapped dipolar
  Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevLett.92.250401
- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*. https://doi.org/10.1103/PhysRevLett.86.377
- S. Sinha and Y. Castin, *Dynamic instability of a rotating Bose–Einstein condensate*.
  https://doi.org/10.1103/PhysRevLett.87.190402
- S. B. Prasad, T. Bland, B. C. Mulkerin, N. G. Parker and A. M. Martin, *Vortex lattice
  formation in dipolar Bose–Einstein condensates via rotation of the polarization*.
  https://doi.org/10.1103/PhysRevA.100.023625
- L. Klaus et al., *Observation of vortices and vortex stripes in a dipolar condensate*.
  https://doi.org/10.1038/s41567-022-01793-8
-/

@[expose] public noncomputable section

namespace ColdAtoms.MagneticStirring

open Real DipolarMagnetostriction MeasureTheory intervalIntegral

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

/-! ## B. Equilibrium and quadrupole frequency -/

/-- The index integral `I_xz` of a spheroid with radii `R`, `R_z` and shape factor `f`. -/
def Ixz (R Rz f : ℝ) : ℝ := -f / (R ^ 2 - Rz ^ 2)

/-- The index integral `I_xx = I_xy` of a spheroid. -/
def Ixx (R Rz f : ℝ) : ℝ := (1 / R ^ 2 + f / (2 * (R ^ 2 - Rz ^ 2))) / 2

/-- The index integral `I_xxz`, by partial fractions in the integral representation. -/
def Ixxz (R Rz f : ℝ) : ℝ := (Ixz R Rz f - Ixx R Rz f) / (R ^ 2 - Rz ^ 2)

/-- The quartic coefficients of `DipolarMagnetostriction` are the index integrals. -/
lemma a₃_eq_Ixx (n₀ R Rz f : ℝ) : a₃ n₀ R Rz f = n₀ / 8 * Ixx R Rz f := by
  simp only [a₃, Ixx]; ring

lemma a₄_eq_Ixz (n₀ R Rz f : ℝ) : a₄ n₀ R Rz f = n₀ / 4 * Ixz R Rz f := by
  simp only [a₄, Ixz, div_eq_mul_inv, mul_inv]; ring

/-- The radial Poisson relation `2 I_xx + I_xz / 2 = 1 / R²`. -/
lemma poisson_radial {R Rz : ℝ} (hD : R ^ 2 - Rz ^ 2 ≠ 0) (f : ℝ) :
    2 * Ixx R Rz f + Ixz R Rz f / 2 = 1 / R ^ 2 := by
  simp only [Ixx, Ixz]
  field_simp
  ring

/-- The anisotropy factor is `2 R² I_xx`. -/
lemma anisotropy_eq_Ixx {R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (f : ℝ) : anisotropy f (R / Rz) = 2 * R ^ 2 * Ixx R Rz f := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  simp only [anisotropy, Ixx]
  field_simp [hR]

/-- The equilibrium radial balance `ω⊥² = ω₀² (1 - ε̄ + (3/2) ε̄ R² I_xz)` in terms of the aspect
ratio `κ = R / R_z`. -/
lemma radialBalance_eq {R Rz : ℝ} (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (ε f : ℝ) :
    1 - ε + 3 / 2 * ε * R ^ 2 * Ixz R Rz f =
      1 - ε - 3 / 2 * ε * ((R / Rz) ^ 2 * f / ((R / Rz) ^ 2 - 1)) := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  simp only [Ixz]
  field_simp
  ring

/-- The quadrupole factor of the aspect ratio. -/
def quadrupoleFactor (f κ : ℝ) : ℝ :=
  κ ^ 2 / (κ ^ 2 - 1) * (1 + (κ ^ 2 + 4) * f / (2 * (κ ^ 2 - 1)))

/-- Squared frequency of the `m = 2` scaling mode, before the equilibrium is used. -/
def quadrupoleSq (ω ω₀ ε R Rz f : ℝ) : ℝ :=
  ω ^ 2 + ω₀ ^ 2 * (1 - ε - 3 / 2 * ε * R ^ 2 * Ixz R Rz f + 3 * ε * R ^ 4 * Ixxz R Rz f)

/-- **Quadrupole frequency.** At equilibrium `ω_Q² = 2 ω⊥² - (3/2) ε̄ ω₀² Q(κ)`. -/
lemma quadrupoleSq_eq {ω ω₀ ε R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0)
    (hD : R ^ 2 - Rz ^ 2 ≠ 0) (f : ℝ)
    (heq : ω ^ 2 = ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * R ^ 2 * Ixz R Rz f)) :
    quadrupoleSq ω ω₀ ε R Rz f =
      2 * ω ^ 2 - 3 / 2 * ε * ω₀ ^ 2 * quadrupoleFactor f (R / Rz) := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  rw [quadrupoleSq]
  nth_rw 1 [heq]
  rw [heq]
  simp only [Ixxz, Ixz, Ixx, quadrupoleFactor]
  field_simp
  ring

/-! ## C. Drive and linear response -/

/-- Ellipticity of the rotating trap equivalent to the `m = 2` part of the dipolar kernel. -/
def drivingEllipticity (ε θ A ω ω₀ : ℝ) : ℝ := 3 / 4 * ε * sin θ ^ 2 * A * (ω₀ ^ 2 / ω ^ 2)

/-- The `m = 2` part acting on the equilibrium density is the elliptic trap of a polarization
`(sin θ, 0, cos θ)` in the co-rotating frame. -/
lemma drivingEllipticity_eq {m ω ω₀ g ε n₀ R Rz f θ : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (hTF : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2) :
    ellipticity m ω (3 * g * ε) n₀ R Rz f (sin θ) (cos θ) =
      drivingEllipticity ε θ (anisotropy f (R / Rz)) ω ω₀ := by
  rw [ellipticity_eq hm hω hR hRz hD hTF, drivingEllipticity]
  ring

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

/-- The relative deformation `(R_x - R_y) / R` for a drive `ε_dr ω⊥² R`. -/
def deformation (εdr ω ωQ Ω : ℝ) : ℝ := 2 * εdr * ω ^ 2 / (ωQ ^ 2 - 4 * Ω ^ 2)

/-- The deformation is twice the response amplitude of `η = (R_x - R_y) / 2`. -/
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

/-- The resonance in terms of the quadrupole factor. -/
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

/-! ## D. Tilt -/

/-- The bracket of the dipolar potential induced by tilting the spheroid by a small angle. -/
def tiltBracket (R Rz f : ℝ) : ℝ :=
  2 / (3 * Rz ^ 2) + 1 / (3 * R ^ 2) + 5 * f / (2 * (R ^ 2 - Rz ^ 2))

/-- Squared frequency of the tilt mode in the aspect ratio. -/
def tiltSq (ω₀ ε f κ : ℝ) : ℝ :=
  ω₀ ^ 2 * (1 + κ ^ 2) * (1 + ε * (2 * κ ^ 2 + 1) / (κ ^ 2 - 1) +
    15 * ε / 2 * (κ ^ 2 * f / (κ ^ 2 - 1) ^ 2))

/-- **Tilt mode.** With `C̄ = 3 g ε̄`, `Λ = 1/R² + 1/R_z²` and `ω₀² = 2 g n₀ / (m R²)`, the tilt
equation `ν'' = -(2 n₀ Λ / m) (g ν + δΦ_xz)` with `δΦ_xz = C̄ R² R_z² B ν / D` oscillates at
`tiltSq`. -/
lemma tiltSq_eq {m g ε n₀ ω₀ R Rz : ℝ} (hm : m ≠ 0) (hR : R ≠ 0) (hRz : Rz ≠ 0)
    (hD : R ^ 2 - Rz ^ 2 ≠ 0) (hTF : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2) (f : ℝ) :
    2 * n₀ * (1 / R ^ 2 + 1 / Rz ^ 2) / m *
        (g + 3 * g * ε * R ^ 2 * Rz ^ 2 * tiltBracket R Rz f / (R ^ 2 - Rz ^ 2)) =
      tiltSq ω₀ ε f (R / Rz) := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  have hgn : g * n₀ / m = ω₀ ^ 2 * R ^ 2 / 2 := by rw [hTF]; field_simp
  have e : 2 * n₀ * (1 / R ^ 2 + 1 / Rz ^ 2) / m *
      (g + 3 * g * ε * R ^ 2 * Rz ^ 2 * tiltBracket R Rz f / (R ^ 2 - Rz ^ 2)) =
      2 * (g * n₀ / m) * (1 / R ^ 2 + 1 / Rz ^ 2) *
        (1 + 3 * ε * R ^ 2 * Rz ^ 2 * tiltBracket R Rz f / (R ^ 2 - Rz ^ 2)) := by
    field_simp
  rw [e, hgn]
  simp only [tiltSq, tiltBracket]
  field_simp
  ring

/-- Without dipolar interaction the tilt mode is at `√(ω⊥² + ω_z²)`. -/
lemma tiltSq_zero {R Rz : ℝ} (hRz : Rz ≠ 0) (ω₀ f : ℝ) :
    tiltSq ω₀ 0 f (R / Rz) = ω₀ ^ 2 + ω₀ ^ 2 * R ^ 2 / Rz ^ 2 := by
  simp only [tiltSq]
  field_simp
  ring

/-- **Driven tilt.** A steady tilt `ν` of the density, `-Ω² ν = -ω_xz² ν - (2 n₀ Λ / m) K₁`
with `K₁ = 3 g ε_dd n₀ sin 2θ f / D`, turns the principal axes by the angle `ϑ` with
`ν = -2 n₀ ϑ D / (R² R_z²)`. -/
lemma drivenTilt_eq {m g ε n₀ ω₀ R Rz ωxz Ω θ f ν ϑ : ℝ} (hm : m ≠ 0) (hn : n₀ ≠ 0)
    (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0) (hΩ : ωxz ^ 2 - Ω ^ 2 ≠ 0)
    (hTF : g * n₀ = m * ω₀ ^ 2 * R ^ 2 / 2)
    (hsteady : -Ω ^ 2 * ν = -ωxz ^ 2 * ν - 2 * n₀ * (1 / R ^ 2 + 1 / Rz ^ 2) / m *
      (3 * g * ε * n₀ * sin (2 * θ) * f / (R ^ 2 - Rz ^ 2)))
    (hν : ν = -2 * n₀ * ϑ * (R ^ 2 - Rz ^ 2) / (R ^ 2 * Rz ^ 2)) :
    ϑ = 3 / 2 * ε * sin (2 * θ) *
      (f * (R / Rz) ^ 2 * (1 + (R / Rz) ^ 2) / ((R / Rz) ^ 2 - 1) ^ 2) *
        (ω₀ ^ 2 / (ωxz ^ 2 - Ω ^ 2)) := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  have hg : g = m * ω₀ ^ 2 * R ^ 2 / (2 * n₀) := by field_simp; linarith
  subst hν
  rw [hg] at hsteady
  field_simp at hsteady ⊢
  linear_combination (-1) * hsteady

/-! ## E. Delayed onset under a sweep -/

/-- A growth rate `G √ω √(Ω - Ω_on)` accumulated over a sweep from the onset `Ω_on` to `Ω_c`. -/
lemma integral_sqrt_growth (G ω a b : ℝ) :
    ∫ x in a..b, G * √ω * √(x - a) = 2 * G / 3 * √ω * (b - a) ^ (3 / 2 : ℝ) := by
  have h : ∫ x in a..b, √(x - a) = 2 / 3 * (b - a) ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => √x) a, sub_self]
    simp_rw [sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [zero_rpow (by norm_num)]
    norm_num
    ring
  rw [intervalIntegral.integral_const_mul, h]
  ring

/-- The critical frequency observed in a sweep at rate `Ω̇` with seed amplification `e^Λ`. -/
def criticalFrequency (Ωon ω Λ sweep G : ℝ) : ℝ :=
  Ωon + ω * (3 * Λ * sweep / (2 * G * ω ^ 2)) ^ (2 / 3 : ℝ)

/-- **Delayed onset.** The accumulated growth `Λ Ω̇` is reached exactly at `criticalFrequency`:
the observed critical frequency lies above the onset by the `2/3` power of the sweep rate. -/
lemma criticalFrequency_spec {Ωon ω Λ sweep G : ℝ} (hω : 0 < ω) (hG : 0 < G)
    (hΛ : 0 ≤ Λ) (hs : 0 ≤ sweep) :
    ∫ x in Ωon..criticalFrequency Ωon ω Λ sweep G, G * √ω * √(x - Ωon) = Λ * sweep := by
  set q := 3 * Λ * sweep / (2 * G * ω ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  rw [integral_sqrt_growth, criticalFrequency, add_sub_cancel_left,
    mul_rpow hω.le (rpow_nonneg hq0 _), ← rpow_mul hq0]
  norm_num
  rw [show ω ^ (3 / 2 : ℝ) = ω * √ω by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hω, rpow_one, sqrt_eq_rpow]]
  rw [hq]
  have hsq : √ω * √ω = ω := mul_self_sqrt hω.le
  field_simp
  linear_combination (Λ * sweep) * hsq

/-! ## F. Surface modes -/

/-- The dimensionless integrals `k_l = R^{2l-2} K_l` of the axisymmetric cloud, by their
recursion in the aspect ratio. Index `0` is unused. -/
def surfaceK (f κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (2 + f) / 3
  | l + 2 => ((2 * (l + 2 : ℝ) - 1) * κ ^ 2 * surfaceK f κ (l + 1) - 2) /
      (2 * (l + 2 : ℝ) * (κ ^ 2 - 1))

/-- The dimensionless integrals `j_l = R^{2l} J_l` entering the `m = l` surface modes. Index `0`
is unused. -/
def surfaceJ (f κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(κ ^ 2 * f / (κ ^ 2 - 1))
  | l + 2 => κ ^ 2 / (κ ^ 2 - 1) * (surfaceJ f κ (l + 1) - surfaceK f κ (l + 2))

/-- Squared frequency `l ω₀² (1 - d_l)` of the `m = l` surface mode, with the dipolar eigenvalue
`d_l = ε̄ (1 - (3/2) j_l)` on `(x + i y)^l`. -/
def surfaceSq (ω₀ ε f κ : ℝ) (l : ℕ) : ℝ :=
  l * ω₀ ^ 2 * (1 - ε * (1 - 3 / 2 * surfaceJ f κ l))

lemma surfaceSq_eq (ω₀ ε f κ : ℝ) (l : ℕ) :
    surfaceSq ω₀ ε f κ l = l * ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * surfaceJ f κ l) := by
  rw [surfaceSq]; ring

/-- The first integral is `R² I_xz`. -/
lemma surfaceJ_one {R Rz : ℝ} (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0) (f : ℝ) :
    surfaceJ f (R / Rz) 1 = R ^ 2 * Ixz R Rz f := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  simp only [surfaceJ, Ixz]
  field_simp

/-- **Kohn mode.** At equilibrium the `l = 1` surface mode oscillates at the radial trap
frequency. -/
lemma surfaceSq_one {ω ω₀ ε R Rz : ℝ} (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0) (f : ℝ)
    (heq : ω ^ 2 = ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * R ^ 2 * Ixz R Rz f)) :
    surfaceSq ω₀ ε f (R / Rz) 1 = ω ^ 2 := by
  rw [surfaceSq_eq, surfaceJ_one hRz hD, heq]
  push_cast
  ring

/-- The first two integrals differ by half the quadrupole factor. -/
lemma two_mul_surfaceJ_sub {κ : ℝ} (hκ : κ ^ 2 - 1 ≠ 0) (f : ℝ) :
    2 * (surfaceJ f κ 1 - surfaceJ f κ 2) = quadrupoleFactor f κ := by
  simp only [surfaceJ, surfaceK, quadrupoleFactor]
  push_cast
  field_simp
  ring

/-- At equilibrium every surface mode is `l ω⊥² - (3/2) l ε̄ ω₀² (j₁ - j_l)`. -/
lemma surfaceSq_eq_sub {ω ω₀ ε f κ : ℝ}
    (heq : ω ^ 2 = ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * surfaceJ f κ 1)) (l : ℕ) :
    surfaceSq ω₀ ε f κ l =
      l * ω ^ 2 - 3 / 2 * l * ε * ω₀ ^ 2 * (surfaceJ f κ 1 - surfaceJ f κ l) := by
  rw [surfaceSq_eq, heq]
  ring

/-- **Quadrupole mode.** The `l = 2` surface mode is the quadrupole mode of section B. -/
lemma surfaceSq_two {ω ω₀ ε R Rz : ℝ} (hR : R ≠ 0) (hRz : Rz ≠ 0) (hD : R ^ 2 - Rz ^ 2 ≠ 0)
    (f : ℝ) (heq : ω ^ 2 = ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * R ^ 2 * Ixz R Rz f)) :
    surfaceSq ω₀ ε f (R / Rz) 2 = quadrupoleSq ω ω₀ ε R Rz f := by
  have hκ : (R / Rz) ^ 2 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hRz)]
    exact div_ne_zero hD (pow_ne_zero 2 hRz)
  have heq' : ω ^ 2 = ω₀ ^ 2 * (1 - ε + 3 / 2 * ε * surfaceJ f (R / Rz) 1) := by
    rw [surfaceJ_one hRz hD, heq]; ring
  rw [surfaceSq_eq_sub heq', quadrupoleSq_eq hR hRz hD f heq,
    ← two_mul_surfaceJ_sub hκ f]
  push_cast
  ring

/-! ## G. Tilted stationary states and the vortex budget -/

/-- Advection of the gradient of the density `n₀₀ (1 - rᵀ S r)` by the co-rotating flow
`v_c = ((α + Ω) y, (α - Ω) x + β z, β y)` of the potential `χ = α x y + β y z`. -/
def advection (Sxx Syy Szz Sxz α β Ω x y z : ℝ) : ℝ :=
  (α + Ω) * y * (Sxx * x + Sxz * z) + ((α - Ω) * x + β * z) * (Syy * y) +
    β * y * (Sxz * x + Szz * z)

lemma advection_eq (Sxx Syy Szz Sxz α β Ω x y z : ℝ) :
    advection Sxx Syy Szz Sxz α β Ω x y z =
      x * y * ((α + Ω) * Sxx + (α - Ω) * Syy + β * Sxz) +
        y * z * ((α + Ω) * Sxz + β * (Syy + Szz)) := by
  rw [advection]; ring

/-- **Continuity.** The tilted density is stationary in the co-rotating frame exactly when the
`x y` and `y z` coefficients of the advection vanish. -/
lemma advection_eq_zero_iff (Sxx Syy Szz Sxz α β Ω : ℝ) :
    (∀ x y z, advection Sxx Syy Szz Sxz α β Ω x y z = 0) ↔
      (α + Ω) * Sxx + (α - Ω) * Syy + β * Sxz = 0 ∧ (α + Ω) * Sxz + β * (Syy + Szz) = 0 := by
  constructor
  · intro h
    have h1 := h 1 1 0
    have h2 := h 0 1 1
    simp only [advection_eq] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x y z
    rw [advection_eq, h1, h2]
    ring

/-- Without tilt the flow is the irrotational quadrupole flow with
`α = Ω (R_x² - R_y²) / (R_x² + R_y²)`. -/
lemma untilted_flow {Rx Ry Rz α β Ω : ℝ} (hx : Rx ≠ 0) (hy : Ry ≠ 0) (hz : Rz ≠ 0)
    (h : ∀ x y z, advection (1 / Rx ^ 2) (1 / Ry ^ 2) (1 / Rz ^ 2) 0 α β Ω x y z = 0) :
    β = 0 ∧ α = Ω * (Rx ^ 2 - Ry ^ 2) / (Rx ^ 2 + Ry ^ 2) := by
  obtain ⟨h1, h2⟩ := (advection_eq_zero_iff _ _ _ _ _ _ _).1 h
  have hpos : 0 < 1 / Ry ^ 2 + 1 / Rz ^ 2 := by positivity
  have hβ : β = 0 := by
    have : β * (1 / Ry ^ 2 + 1 / Rz ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  refine ⟨hβ, ?_⟩
  subst hβ
  have hs : Rx ^ 2 + Ry ^ 2 ≠ 0 := by positivity
  field_simp at h1 ⊢
  linarith

/-- The kinetic part `|v|² / 2 - (Ω × r) · v` of the co-rotating Bernoulli equation for the
potential `χ = α x y + β y z`, by quadratic coefficient. -/
lemma bernoulli_kinetic (α β Ω x y z : ℝ) :
    ((α * y) ^ 2 + (α * x + β * z) ^ 2 + (β * y) ^ 2) / 2 -
        ((-Ω * y) * (α * y) + (Ω * x) * (α * x + β * z)) =
      x ^ 2 * (α ^ 2 / 2 - Ω * α) + y ^ 2 * ((α ^ 2 + β ^ 2) / 2 + Ω * α) +
        z ^ 2 * (β ^ 2 / 2) + x * z * (α * β - Ω * β) := by
  ring

/-- Angular momentum per atom, in units of `m`, of the untilted quadrupole flow, from the
Thomas–Fermi moments `⟨x²⟩ = R_x² / 7`, `⟨y²⟩ = R_y² / 7`. -/
lemma flow_angularMomentum {Rx Ry : ℝ} (h : Rx ^ 2 + Ry ^ 2 ≠ 0) (Ω : ℝ) :
    Ω * (Rx ^ 2 - Ry ^ 2) / (Rx ^ 2 + Ry ^ 2) * (Rx ^ 2 / 7 - Ry ^ 2 / 7) =
      Ω / 7 * (Rx ^ 2 - Ry ^ 2) ^ 2 / (Rx ^ 2 + Ry ^ 2) := by
  field_simp

/-- A vortex at radius `r` in a Thomas–Fermi cloud carries `(1 - r² / R²)^{5/2}` quanta per atom;
averaged over a uniform areal distribution this is `2 / 7`. -/
lemma vortex_average : ∫ u in (0 : ℝ)..1, (1 - u) ^ (5 / 2 : ℝ) = 2 / 7 := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (5 / 2 : ℝ))
    (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self] at h
  rw [h, intervalIntegral.integral_symm, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- **Vortex number.** If the angular momentum `L` per atom present at the instability, in units
of `ħ`, is carried by `N_v` uniformly spread vortices, then `N_v = (7/2) L`. -/
lemma vortex_number {L Nv : ℝ} (h : L = 2 / 7 * Nv) : Nv = 7 / 2 * L := by
  rw [h]; ring

/-- **Seed amplification.** A mode of energy `N μ a²` seeded at energy `E` grows to the observed
relative amplitude `a_obs` after `e^Λ` with `Λ = (1/2) log (N μ a_obs² / E)`. -/
lemma seed_amplification {Nμ E aObs : ℝ} (hN : 0 < Nμ) (hE : 0 < E) (ha : 0 < aObs) :
    log (aObs / √(E / Nμ)) = 1 / 2 * log (Nμ * aObs ^ 2 / E) := by
  have hs : 0 < √(E / Nμ) := sqrt_pos.2 (div_pos hE hN)
  rw [log_div ha.ne' hs.ne', log_sqrt (div_pos hE hN).le, log_div hE.ne' hN.ne',
    log_div (by positivity) hE.ne', log_mul hN.ne' (by positivity), log_pow]
  push_cast
  ring

end ColdAtoms.MagneticStirring
