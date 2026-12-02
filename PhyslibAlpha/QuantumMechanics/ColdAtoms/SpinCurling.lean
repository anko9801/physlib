/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpheroid
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingFieldSpin
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curling instability of a polarized dipolar condensate

At low field a stretched dipolar condensate first loses its polarization to a curling texture.

## i. Overview

A condensate polarized along a field `ω_L ẑ` has spin energy
`-ω_L ∫ n m_z + (E_d / 2) ∫ |∇φ|² + (D' / 2) ∫ n |∇m̂|²`, with the magnetostatic potential of the
magnetic charge `∇ · (n m̂)` and the spin stiffness `D' = ħ / (4 π m)`. To second order in the
transverse tilt the local stiffness is the internal field `ω_L - E_d Φ_zz`, where `Φ_zz` is the
demagnetizing curvature of the Thomas–Fermi spheroid, `(1 - f) / 3 - α ρ² - β z²`.

An azimuthal tilt, the curling mode, carries no magnetic charge. It softens first, where the
internal field turns negative, before the radial flower mode. The two quadratures are canonically
conjugate under precession, so a negative curling stiffness with a positive flower stiffness
grows exponentially at `2 π √(|λ_φ| λ_r)` without dissipation. In the harmonic approximation of
the internal-field well the threshold lies below the centre reversal `E_d (1 - f) / 3` by the
zero-point energy of the stiffness.

Every threshold of this kind is a well depth minus the zero-point level of a separable harmonic
well, `(2 n + 1) √(D' K)` per axis. These levels are those of the Physlib harmonic oscillator, and
the same form gives the vortex-core thresholds of `VortexCoreBarnett`.

In a rotating condensate the spin sees the local angular velocity `v_φ / ρ` of the superfluid:
every Larmor frequency shifts by it. A single vortex gives the centrifugal term of the core
channel; a vortex lattice, coarse-grained to rigid rotation, gives the Barnett field. Without
circulation nothing shifts. In a field tilted from the rotation axis the uniform magnetization
lags the field, through the Barnett field and the shape anisotropy `-(2/7) E_d f` of the cloud.

## ii. Key results

- `demagnetizingCurvature_eq` gives `Φ_zz = (1 - f) / 3 - α ρ² - β z²` from the spheroid.
- `precession_growth` gives the exponential growth of the curling mode.
- `curlingThreshold_lt` places the curling threshold below the centre reversal.
- `spinStiffness_eq` gives `D' = ħ / (4 π m)`.
- `oscillatorLevel_eq_eigenValue` identifies the well levels with the Physlib oscillator.
- `vortexShift_eq` and `threshold_split` give the Barnett shift of the thresholds through the
  superfluid circulation.
- `averageCurvature_eq`, `shapeAnisotropy_eq` and `uniform_lag` give the lag of a uniform
  magnetization behind a tilted rotating field.

## iii. Table of contents

- A. Internal field of the spheroid
- B. Precession and growth
- C. Harmonic wells
- D. Curling threshold
- E. Rotation and the Barnett shift
- F. Uniform magnetization in a tilted rotating field

## iv. References

- W. F. Brown, *Criterion for uniform micromagnetization*.
  https://doi.org/10.1103/PhysRev.105.1479
- E. H. Frei, S. Shtrikman and D. Treves, *Critical size and nucleation field of ideal
  ferromagnetic particles*. https://doi.org/10.1103/PhysRev.106.446
- Y. Kawaguchi, H. Saito and M. Ueda, *Spontaneous circulation in ground-state spinor dipolar
  Bose–Einstein condensates*. https://doi.org/10.1103/PhysRevLett.97.130404
-/

@[expose] public noncomputable section

namespace ColdAtoms.SpinCurling

open Real

/-! ## A. Internal field of the spheroid -/

/-- Radial curvature `α = -f / (2 D)` of the demagnetizing field. -/
def curvatureρ (S : Spheroid) : ℝ := -S.f / (2 * S.D)

/-- Axial curvature `β = 1 / R_z² + f / D` of the demagnetizing field. -/
def curvatureZ (S : Spheroid) : ℝ := 1 / S.Rz ^ 2 + S.f / S.D

/-- **Demagnetizing curvature.** For a cloud polarized along `z`,
`Φ_zz = -∂_z² φ / n₀ = (1 - f) / 3 - α ρ² - β z²`. -/
lemma demagnetizingCurvature_eq (S : Spheroid) {n₀ : ℝ} (hn : n₀ ≠ 0) (x y z : ℝ) :
    -S.φzz n₀ x y z / n₀ =
      (1 - S.f) / 3 - curvatureρ S * (x ^ 2 + y ^ 2) - curvatureZ S * z ^ 2 := by
  have hD := S.D_ne_zero
  simp only [Spheroid.φzz, Spheroid.a₂, Spheroid.a₄, Spheroid.a₅, Spheroid.Iz, Spheroid.Ixz,
    Spheroid.Izz, curvatureρ, curvatureZ]
  field_simp
  ring

/-- The internal field `ω_L - E_d Φ_zz` felt by a transverse tilt. -/
def internalField (S : Spheroid) (ωL Ed x y z : ℝ) : ℝ :=
  ωL - Ed * ((1 - S.f) / 3 - curvatureρ S * (x ^ 2 + y ^ 2) - curvatureZ S * z ^ 2)

/-- The internal field vanishes at the centre exactly at the reversal field `E_d (1 - f) / 3`. -/
lemma internalField_center (S : Spheroid) (ωL Ed : ℝ) :
    internalField S ωL Ed 0 0 0 = ωL - Ed * (1 - S.f) / 3 := by
  rw [internalField]; ring

/-- For a uniform sphere tilted rigidly, the demagnetizing energies of the axial and transverse
components cancel and the stiffness is the external field alone. -/
lemma rigid_sphere (ωL Ed t : ℝ) :
    (ωL - Ed / 3) * t ^ 2 / 2 + Ed / 2 * (1 / 3) * t ^ 2 = ωL * t ^ 2 / 2 := by
  ring

/-! ## B. Precession and growth -/

/-- **Precession growth.** The flower and curling quadratures `a_r`, `a_φ` obey
`ȧ_r = -2 π h_φ a_φ` and `ȧ_φ = 2 π h_r a_r`. With a negative curling stiffness `h_φ < 0` and a
positive flower stiffness `h_r > 0` they grow together at `Γ = 2 π √(-h_φ h_r)`. -/
lemma precession_growth {hφ hr : ℝ} (hφ0 : hφ < 0) (hr0 : 0 < hr) (t : ℝ) :
    let Γ := 2 * π * √(-hφ * hr)
    HasDerivAt (fun s => exp (Γ * s)) (-2 * π * hφ * (-Γ / (2 * π * hφ) * exp (Γ * t))) t ∧
    HasDerivAt (fun s => -Γ / (2 * π * hφ) * exp (Γ * s)) (2 * π * hr * exp (Γ * t)) t := by
  intro Γ
  have hπ : π ≠ 0 := pi_ne_zero
  have hφ' : hφ ≠ 0 := hφ0.ne
  have hsq : √(-hφ * hr) ^ 2 = -hφ * hr := sq_sqrt (by nlinarith)
  have hexp : HasDerivAt (fun s => exp (Γ * s)) (exp (Γ * t) * Γ) t := by
    simpa using ((hasDerivAt_id t).const_mul Γ).exp
  constructor
  · convert hexp using 1
    field_simp
  · convert hexp.const_mul (-Γ / (2 * π * hφ)) using 1
    simp only [Γ]
    field_simp
    have hsq' : √(-(hr * hφ)) ^ 2 = -(hr * hφ) := sq_sqrt (by nlinarith)
    linear_combination hsq'

/-! ## C. Harmonic wells -/

/-- The `n`th level `(2 n + 1) √(D' K)` of `-D' ∂² + K x²`. -/
def oscillatorLevel (D' K : ℝ) (n : ℕ) : ℝ := (2 * n + 1) * √(D' * K)

/-- The levels are those of the Physlib oscillator, with `D' = ħ² / (2 m)` and `K = m ω² / 2`. -/
lemma oscillatorLevel_eq_eigenValue (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
    (n : ℕ) :
    oscillatorLevel ((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) (Q.m * Q.ω ^ 2 / 2) n = Q.eigenValue n := by
  have hm := Q.hm
  have hω := Q.hω
  have hℏ : (0 : ℝ) < Constants.ℏ := Constants.ℏ.2
  have h : (Constants.ℏ : ℝ) ^ 2 / (2 * Q.m) * (Q.m * Q.ω ^ 2 / 2) =
      (Constants.ℏ * Q.ω / 2) ^ 2 := by
    field_simp
  rw [oscillatorLevel, h, sqrt_sq (by positivity),
    QuantumMechanics.OneDimension.HarmonicOscillator.eigenValue]
  ring

/-- Level of the separable well `-D' ∇² + K_ρ ρ² + K_z z²` in the state `(n_x, n_y, n_z)`. -/
def wellLevel (D' Kρ Kz : ℝ) (nx ny nz : ℕ) : ℝ :=
  oscillatorLevel D' Kρ nx + oscillatorLevel D' Kρ ny + oscillatorLevel D' Kz nz

/-- The `l = 1` radial, axial-ground level `4 √(D' K_ρ) + √(D' K_z)` of the separable well. -/
lemma wellLevel_one (D' Kρ Kz : ℝ) :
    wellLevel D' Kρ Kz 1 0 0 = 4 * √(D' * Kρ) + √(D' * Kz) := by
  simp only [wellLevel, oscillatorLevel]
  push_cast
  ring

/-! ## D. Curling threshold -/

/-- Spin stiffness `(ħ² / 2m) (F / 2) / (F h) = D' / 2` per atom of a spin-`F` coherent state,
in frequency units, with `D' = ħ / (4 π m)`. -/
lemma spinStiffness_eq {ħ m F : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hF : F ≠ 0) :
    ħ ^ 2 / (2 * m) * (F / 2) / (F * (2 * π * ħ)) = ħ / (4 * π * m) / 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Curling threshold: the centre reversal `E_d (1 - f) / 3` of the internal field minus the
`l = 1` level of the internal-field well `-D' ∇² + E_d α ρ² + E_d β z²`. -/
def curlingThreshold (S : Spheroid) (Ed D' : ℝ) : ℝ :=
  Ed * (1 - S.f) / 3 - wellLevel D' (Ed * curvatureρ S) (Ed * curvatureZ S) 1 0 0

/-- The closed form `E_d (1 - f) / 3 - 4 √(D' E_d α) - √(D' E_d β)`. -/
lemma curlingThreshold_eq (S : Spheroid) (Ed D' : ℝ) :
    curlingThreshold S Ed D' = Ed * (1 - S.f) / 3 - 4 * √(D' * (Ed * curvatureρ S)) -
      √(D' * (Ed * curvatureZ S)) := by
  rw [curlingThreshold, wellLevel_one]
  ring

/-- The radial curvature of the internal-field well is positive. -/
lemma curvatureρ_pos (S : Spheroid) : 0 < curvatureρ S := by
  have h := S.Ixz_pos
  rw [Spheroid.Ixz] at h
  rw [curvatureρ, mul_comm, ← div_div, neg_div]
  rw [neg_div] at h
  exact div_pos h two_pos

/-- The curling mode goes soft only below the centre reversal of the internal field. -/
lemma curlingThreshold_lt (S : Spheroid) {Ed D' : ℝ} (hE : 0 < Ed) (hD : 0 < D') :
    curlingThreshold S Ed D' < Ed * (1 - S.f) / 3 := by
  have h1 : 0 < √(D' * (Ed * curvatureρ S)) := sqrt_pos.2 (by
    have := curvatureρ_pos S; positivity)
  have h2 : 0 ≤ √(D' * (Ed * curvatureZ S)) := sqrt_nonneg _
  rw [curlingThreshold_eq]
  linarith

/-! ## E. Rotation and the Barnett shift -/

/-- **Flow shift.** Writing the flipped amplitude as `ψ₀ u` over a condensate with superfluid
velocity `v_s`, the cross term `ħ n v_s · Im(u* ∇u)` of a mode with `u ∝ e^{-iφ}` shifts the
Larmor frequency by the local angular velocity `v_φ / ρ`. A vortex of winding `w`, with
`v_φ = ħ w / (m ρ)`, gives `2 w D' / ρ²` in hertz. -/
lemma vortexShift_eq {ħ m ρ : ℝ} (hm : m ≠ 0) (hρ : ρ ≠ 0) (w : ℝ) :
    ħ * w / (m * ρ) / ρ / (2 * π) = 2 * w * (ħ / (4 * π * m)) / ρ ^ 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- A vortex lattice coarse-grained to rigid rotation, `v_φ = Ω ρ`, shifts every mode by the
rotation frequency itself. -/
lemma rigidShift_eq {ρ : ℝ} (hρ : ρ ≠ 0) (Ω : ℝ) : Ω * ρ / ρ = Ω := by
  field_simp

/-- In the rotating frame the shift is counted as `+Ω` from `-Ω F_z`, `-Ω` from `-Ω L_z` (the
flipped component winds once less) and `-Ω` from the flow, in total `-Ω`. -/
lemma rotatingFrame_count (Ω : ℝ) : Ω + -Ω + -Ω = -Ω := by ring

/-- **Barnett shift of the threshold.** With the threshold `B_eff` of the rigidly rotating cloud,
the laboratory thresholds for rotation parallel and antiparallel to the field differ by twice the
Barnett field. -/
lemma threshold_split {gμ : ℝ} (Beff Ω : ℝ) :
    (Beff + RotatingFieldSpin.barnettField gμ Ω) - (Beff - RotatingFieldSpin.barnettField gμ Ω) =
      2 * (Constants.ℏ : ℝ) / gμ * Ω := by
  rw [RotatingFieldSpin.barnettField]
  ring

/-! ## F. Uniform magnetization in a tilted rotating field -/

/-- **Averaged demagnetizing factor.** With the Thomas–Fermi moments `⟨ρ²⟩ = 2 R² / 7` and
`⟨z²⟩ = R_z² / 7`, the density-weighted mean of `Φ_zz` is `(4/7) (1 - f) / 3`. -/
lemma averageCurvature_eq (S : Spheroid) :
    (1 - S.f) / 3 - curvatureρ S * (2 * S.R ^ 2 / 7) - curvatureZ S * (S.Rz ^ 2 / 7) =
      4 / 7 * ((1 - S.f) / 3) := by
  have := S.Rz_ne_zero; have hD := S.D_ne_zero
  simp only [curvatureρ, curvatureZ]
  rw [Spheroid.D] at *
  field_simp
  ring

/-- Shape anisotropy `K_s = E_d (τ_zz - τ_xx)` of a uniformly magnetized cloud, with
`τ_xx = (4/7 - τ_zz) / 2` from `Σ Φ_aa = n` and `⟨n⟩ = 4/7`. -/
def shapeAnisotropy (S : Spheroid) (Ed : ℝ) : ℝ :=
  Ed * (4 / 7 * ((1 - S.f) / 3) - (4 / 7 - 4 / 7 * ((1 - S.f) / 3)) / 2)

/-- The shape anisotropy is `-(2/7) E_d f`: an easy axis for prolate clouds and an easy plane
for oblate ones. -/
lemma shapeAnisotropy_eq (S : Spheroid) (Ed : ℝ) : shapeAnisotropy S Ed = -(2 / 7) * Ed * S.f := by
  rw [shapeAnisotropy]; ring

/-- Energy per atom, in hertz, of a uniform magnetization `(sin ψ, 0, cos ψ)` in the rotating
frame, with the rotating-frame Larmor vector `(ω_L sin θ, 0, ω_L cos θ - Ω)` and shape
anisotropy `K_s`. -/
def uniformEnergy (ωL Ω θ Ks ψ : ℝ) : ℝ :=
  -(ωL * sin θ) * sin ψ - (ωL * cos θ - Ω) * cos ψ + Ks / 2 * cos ψ ^ 2

lemma hasDerivAt_uniformEnergy (ωL Ω θ Ks ψ : ℝ) :
    HasDerivAt (uniformEnergy ωL Ω θ Ks)
      (ωL * sin (ψ - θ) - Ω * sin ψ - Ks / 2 * sin (2 * ψ)) ψ := by
  have h := (((hasDerivAt_sin ψ).const_mul (-(ωL * sin θ))).sub
    ((hasDerivAt_cos ψ).const_mul (ωL * cos θ - Ω))).add
    (((hasDerivAt_cos ψ).pow 2).const_mul (Ks / 2))
  convert h using 1
  · funext x; simp [uniformEnergy]
  · rw [sin_sub, sin_two_mul]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- **Lag of the magnetization.** A stationary uniform magnetization lags the field by
`ψ - θ` with `ω_L sin (ψ - θ) = Ω sin ψ + (K_s / 2) sin 2ψ`: the Barnett field and the shape
anisotropy add for an oblate cloud rotating along the field and cancel against it. -/
lemma uniform_lag {ωL Ω θ Ks ψ : ℝ} (h : IsLocalMin (uniformEnergy ωL Ω θ Ks) ψ) :
    ωL * sin (ψ - θ) = Ω * sin ψ + Ks / 2 * sin (2 * ψ) := by
  have := IsLocalMin.hasDerivAt_eq_zero h (hasDerivAt_uniformEnergy ωL Ω θ Ks ψ)
  linarith

end ColdAtoms.SpinCurling
