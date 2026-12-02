/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.SpinCurling
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingFieldSpin
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE

/-!
# The Barnett threshold of a vortex core in a stretched spinor condensate

A singly quantized vortex core binds a spin-flipped state below a threshold Larmor frequency.

## i. Overview

A condensate in the stretched state `m = -F` sits in a static field along the trap axis. The
transverse part of its own dipolar field couples `m = -F` to `m = -F + 1`. From the quartic
potential of the Thomas–Fermi cloud this coupling is proportional to `z ρ e^{-iφ}`. Acting on
a vortex of winding `w` it sources a state of orbital angular momentum `w - 1`, odd in `z`.

The flipped state sees the same density potential as the condensate, and gains one Larmor
quantum `ħ ω_L` of Zeeman energy. It becomes favourable when `ħ ω_L < μ - ε`, where `ε` is the
energy of its spatial mode. Near the core the radial operator has an `l = 0` bound state at
depth `c g n_loc`; along the core the local density turns this into a harmonic well of
frequency `√c ω_z`. The lowest mode odd in `z` is the first excited level of that oscillator.
The binding energy `E_b = c μ - 3 ħ √c ω_z / 2` is the Barnett threshold. The depth constant
`c` comes from a numerical solution of the vortex profile and is kept as a parameter.

In a field tilted by `θ'` from the vortex axis, inversion symmetry still selects modes odd along
the core. The transverse source splits into channels feeding vortices of winding `±1`, with the
strengths `(1 + cos θ') (2 cos θ' - 1) / 2` and `(1 - cos θ') (1 + 2 cos θ') / 2`. In the
rotating frame the resonance condition is `ħ (ω_eff + w Ω) = E_b`; for the two senses of
rotation the resonant fields differ by exactly twice the Barnett field times `cos θ`.

The same transverse field tilts the whole polarized cloud, which produces `m = -5` without any
vortex. Around a core the flipped component forms a halo of size `√(ħ / (2 m ω_L))`. The polarized
state itself is stable only while the external field exceeds the demagnetizing field at the
centre, `ε_dd g n₀ (1 - f) / (6 g_F μ_B)`.

## ii. Key results

- `coupling_eq` gives the transverse dipolar coupling `-(√3 / 2) ε_dd g n₀ f z ρ e^{-iφ} / D`.
- `coupling_neg_z` and `source_angular` give the parity and angular-momentum selection rules.
- `axialLevel_eq` writes the potential along the core as a harmonic well.
- `axialOscillator_eigenValue_one` and `eigenfunction_one_odd` identify the lowest odd mode.
- `flip_iff_lt_bindingEnergy` is the Barnett threshold `ħ ω_L < E_b`.
- `channelPlus_eq` and `channelMinus_eq` give the channel strengths in a tilted field.
- `effectiveFrequency_resonantLarmor` and `resonantField_sub` give the core resonance in a
  rotating tilted field and its splitting `2 B_Ω cos θ` between the senses of rotation.
- `haloLength` and `haloStrength` set the scale of the flipped halo around a core.
- `criticalField_eq` gives the field below which the polarized state
  loses stability, and `precession_average` the factor `3/2` of a non-adiabatic release.
- `bindingEnergy_eq_level` and `coreThreshold` write every core threshold as a well depth
  minus a harmonic level of `SpinCurling`.

## iii. Table of contents

- A. Transverse dipolar coupling and selection rules
- B. Energetics of the flipped core
- C. Tilted rotating field
- D. Bulk tilt and the stability of the polarized state
- E. Azimuthal core channel

## iv. References

- Y. Kawaguchi, H. Saito and M. Ueda, *Einstein–de Haas effect in dipolar Bose–Einstein
  condensates*. https://doi.org/10.1103/PhysRevLett.96.080405
- K. Gawryluk, M. Brewczyk, K. Bongs and M. Gajda, *Resonant Einstein–de Haas effect in a
  rubidium condensate*. https://doi.org/10.1103/PhysRevLett.99.130401
- D. H. J. O'Dell, S. Giovanazzi and C. Eberlein, *Exact hydrodynamics of a trapped dipolar
  Bose–Einstein condensate*. https://doi.org/10.1103/PhysRevLett.92.250401
-/

@[expose] public noncomputable section

namespace ColdAtoms.VortexCoreBarnett

open Real QuantumMechanics.OneDimension

/-! ## A. Transverse dipolar coupling and selection rules -/

/-- The lowering combination `∂_z (∂ₓ - i ∂ᵧ) φ` of the Thomas–Fermi potential. -/
lemma lowering_eq (S : Spheroid) (n₀ x y z : ℝ) :
    (S.φxz n₀ x z : ℂ) - Complex.I * S.φyz n₀ y z = 4 * S.a₄ n₀ * z * (x - Complex.I * y) := by
  simp only [Spheroid.φxz, Spheroid.φyz]
  push_cast
  ring

/-- In cylindrical coordinates `x - i y = ρ e^{-iφ}`. -/
lemma sub_I_mul_eq (ρ φ : ℝ) :
    ((ρ * cos φ : ℝ) : ℂ) - Complex.I * (ρ * sin φ : ℝ) = ρ * Complex.exp (-Complex.I * φ) := by
  rw [show -Complex.I * φ = (-φ : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Coupling `ħ Ω_c` of `m = -F` to `m = -F + 1` by the transverse dipolar field, for `F = 6`.
The prefactor `√12 / 2` is the matrix element of the raising operator and `κ` is
`g_F μ_B μ₀ μ`. -/
def coupling (S : Spheroid) (κ n₀ ρ φ z : ℝ) : ℂ :=
  √12 / 2 * κ * (4 * S.a₄ n₀ * z * (ρ * Complex.exp (-Complex.I * φ)))

/-- With `g_F μ_B μ₀ μ n₀ = ε_dd g n₀ / 2` the coupling is
`-(√3 / 2) ε_dd g n₀ f z ρ e^{-iφ} / (R² - R_z²)`. -/
lemma coupling_eq (S : Spheroid) {κ ε g n₀ : ℝ} (hκ : κ = ε * g / 2) (ρ φ z : ℝ) :
    coupling S κ n₀ ρ φ z =
      -(√3 / 2) * ε * g * n₀ * S.f * (z * ρ * Complex.exp (-Complex.I * φ)) / S.D := by
  have h12 : √12 = 2 * √3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hD' : ((S.D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S.D_ne_zero
  simp only [coupling, Spheroid.a₄, Spheroid.Ixz, h12, hκ]
  push_cast
  field_simp

/-- The coupling is odd under `z ↦ -z`, so the flipped state is odd along the core. -/
lemma coupling_neg_z (S : Spheroid) (κ n₀ ρ φ z : ℝ) :
    coupling S κ n₀ ρ φ (-z) = -coupling S κ n₀ ρ φ z := by
  simp only [coupling]
  push_cast
  ring

/-- Acting on a vortex of winding `w` the coupling sources angular momentum `w - 1`. -/
lemma source_angular (w : ℤ) (φ : ℝ) :
    Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * (w * φ)) =
      Complex.exp (Complex.I * ((w - 1 : ℤ) * φ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## B. Energetics of the flipped core -/

/-- A flipped atom with spatial energy `ε` lies below the condensate at chemical potential
`μ` exactly when the Larmor quantum is smaller than `μ - ε`. -/
lemma flip_below_iff (ε μ ℏωL : ℝ) : ε - 5 * ℏωL < μ - 6 * ℏωL ↔ ℏωL < μ - ε := by
  constructor <;> intro h <;> linarith

/-- Energy of the core-bound radial mode at height `z`, with local interaction
`μ (1 - z² / R_z²)` and depth constant `c`. -/
def axialLevel (c μ Rz z : ℝ) : ℝ := μ - c * (μ * (1 - z ^ 2 / Rz ^ 2))

/-- With `μ = m ω_z² R_z² / 2` the core is a harmonic well of frequency `√c ω_z`. -/
lemma axialLevel_eq {c m ωz Rz : ℝ} (hc : 0 ≤ c) (hRz : Rz ≠ 0) (z : ℝ) :
    axialLevel c (m * ωz ^ 2 * Rz ^ 2 / 2) Rz z =
      m * ωz ^ 2 * Rz ^ 2 / 2 - c * (m * ωz ^ 2 * Rz ^ 2 / 2) +
        m * (√c * ωz) ^ 2 * z ^ 2 / 2 := by
  rw [axialLevel, mul_pow, sq_sqrt hc]
  field_simp
  ring

/-- The harmonic oscillator along the vortex core. -/
def axialOscillator {m ωz c : ℝ} (hm : 0 < m) (hωz : 0 < ωz) (hc : 0 < c) :
    HarmonicOscillator where
  m := m
  ω := √c * ωz
  hω := mul_pos (sqrt_pos.2 hc) hωz
  hm := hm

lemma axialOscillator_eigenValue_one {m ωz c : ℝ} (hm : 0 < m) (hωz : 0 < ωz) (hc : 0 < c) :
    (axialOscillator hm hωz hc).eigenValue 1 = 3 / 2 * Constants.ℏ * (√c * ωz) := by
  simp only [HarmonicOscillator.eigenValue, axialOscillator]
  ring

/-- The first excited mode along the core is odd in `z`. -/
lemma eigenfunction_one_odd (Q : HarmonicOscillator) (x : ℝ) :
    Q.eigenfunction 1 (-x) = -Q.eigenfunction 1 x := by
  have h := congrFun (Q.eigenfunction_parity 1) x
  simpa [HilbertSpace.parityOperator] using h

/-- It is the lowest of the odd modes. -/
lemma eigenValue_one_le_of_odd (Q : HarmonicOscillator) {n : ℕ} (hn : Odd n) :
    Q.eigenValue 1 ≤ Q.eigenValue n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.pos
  simp only [HarmonicOscillator.eigenValue]
  have : 0 < (Constants.ℏ : ℝ) * Q.ω := mul_pos Constants.ℏ.2 Q.hω
  nlinarith

/-- The binding energy of the core relative to the chemical potential. -/
def bindingEnergy (c μ ωz : ℝ) : ℝ := c * μ - 3 / 2 * √c * Constants.ℏ * ωz

/-- The binding energy is the core depth minus the first odd level of the axial well. -/
lemma bindingEnergy_eq_level {m ωz c : ℝ} (hm : 0 < m) (hωz : 0 < ωz) (hc : 0 < c) (μ : ℝ) :
    bindingEnergy c μ ωz = c * μ -
      SpinCurling.oscillatorLevel ((Constants.ℏ : ℝ) ^ 2 / (2 * m)) (m * (√c * ωz) ^ 2 / 2) 1 := by
  have h := SpinCurling.oscillatorLevel_eq_eigenValue (axialOscillator hm hωz hc) 1
  rw [show (axialOscillator hm hωz hc).m = m from rfl,
    show (axialOscillator hm hωz hc).ω = √c * ωz from rfl] at h
  rw [h, axialOscillator_eigenValue_one, bindingEnergy]
  ring

/-- **Barnett threshold.** A flipped atom in the lowest mode odd along the core lies below the
condensate exactly when `ħ ω_L` is below the binding energy `c μ - 3 ħ √c ω_z / 2`. -/
lemma flip_iff_lt_bindingEnergy {m ωz c : ℝ} (hm : 0 < m) (hωz : 0 < ωz) (hc : 0 < c)
    (μ ℏωL : ℝ) :
    (μ - c * μ + (axialOscillator hm hωz hc).eigenValue 1) - 5 * ℏωL < μ - 6 * ℏωL ↔
      ℏωL < bindingEnergy c μ ωz := by
  rw [flip_below_iff, axialOscillator_eigenValue_one, bindingEnergy]
  constructor <;> intro h <;> linarith

/-! ## C. Tilted rotating field -/

/-- Contracting the transverse lowering field of the tilted axis `(sin θ', 0, cos θ')` with the
`x z` and `y z` parts of the dipolar field gradient gives `(c² - s²) x - i c y`, which splits
into the two vortex channels `x ± i y`. -/
lemma channel_decomposition (c s x y : ℝ) :
    (((c ^ 2 - s ^ 2) * x : ℝ) : ℂ) - Complex.I * (c * y : ℝ) =
      ((c ^ 2 - s ^ 2 - c) / 2 : ℝ) * (x + Complex.I * y) +
        ((c ^ 2 - s ^ 2 + c) / 2 : ℝ) * (x - Complex.I * y) := by
  push_cast
  ring

/-- Strength of the channel feeding a vortex of winding `+1`, relative to the untilted field. -/
def channelPlus (θ' : ℝ) : ℝ := (cos θ' ^ 2 - sin θ' ^ 2 + cos θ') / 2

/-- Strength of the channel feeding a vortex of winding `-1`. -/
def channelMinus (θ' : ℝ) : ℝ := (cos θ' ^ 2 - sin θ' ^ 2 - cos θ') / 2

/-- The `w = +1` channel is the Wigner function `d²₁₁(θ') = (1 + cos θ') (2 cos θ' - 1) / 2`. -/
lemma channelPlus_eq (θ' : ℝ) :
    channelPlus θ' = (1 + cos θ') * (2 * cos θ' - 1) / 2 := by
  rw [channelPlus]
  linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq θ'

/-- The `w = -1` channel is `-(1 - cos θ') (1 + 2 cos θ') / 2`. -/
lemma channelMinus_eq (θ' : ℝ) :
    channelMinus θ' = -((1 - cos θ') * (1 + 2 * cos θ') / 2) := by
  rw [channelMinus]
  linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq θ'

/-- Without tilt only the `w = +1` channel is open. -/
lemma channel_zero : channelPlus 0 = 1 ∧ channelMinus 0 = 0 := by
  simp [channelPlus, channelMinus]

/-- The `w = +1` channel closes at `θ' = 60°`. -/
lemma channelPlus_pi_div_three : channelPlus (π / 3) = 0 := by
  rw [channelPlus_eq, cos_pi_div_three]
  ring

/-- In the plane of rotation the two channels are equally strong. -/
lemma channel_pi_div_two : channelPlus (π / 2) = -(1 / 2) ∧ channelMinus (π / 2) = -(1 / 2) := by
  simp only [channelPlus, channelMinus, cos_pi_div_two, sin_pi_div_two]
  norm_num

/-- **Resonance in the rotating frame.** Moving one atom from the condensate with a vortex of
winding `w`, at rotating-frame chemical potential `μ - ħ Ω w`, to the core state at `μ - E_b`
costs no energy exactly when `ħ (ω_eff + w Ω) = E_b`. -/
lemma core_resonance_iff (μ Eb ħωeff ħΩw : ℝ) :
    (μ - Eb) - 5 * ħωeff = (μ - ħΩw) - 6 * ħωeff ↔ ħωeff + ħΩw = Eb := by
  constructor <;> intro h <;> linarith

/-- The Larmor frequency at which the effective frequency equals `E`. -/
def resonantLarmor (E Ω θ : ℝ) : ℝ := Ω * cos θ + √(E ^ 2 - Ω ^ 2 * sin θ ^ 2)

lemma effectiveFrequency_resonantLarmor {E Ω θ : ℝ} (hE : 0 ≤ E)
    (h : Ω ^ 2 * sin θ ^ 2 ≤ E ^ 2) :
    RotatingFieldSpin.effectiveFrequency (resonantLarmor E Ω θ) Ω θ = E := by
  have hsq := RotatingFieldSpin.effectiveFrequency_sq_eq (resonantLarmor E Ω θ) Ω θ
  have hr : √(E ^ 2 - Ω ^ 2 * sin θ ^ 2) ^ 2 = E ^ 2 - Ω ^ 2 * sin θ ^ 2 :=
    sq_sqrt (by linarith)
  have h2 : RotatingFieldSpin.effectiveFrequency (resonantLarmor E Ω θ) Ω θ ^ 2 = E ^ 2 := by
    rw [hsq, resonantLarmor]
    linear_combination (Ω ^ 2 * sin θ ^ 2 + √(E ^ 2 - Ω ^ 2 * sin θ ^ 2) ^ 2 +
      2 * Ω * cos θ * √(E ^ 2 - Ω ^ 2 * sin θ ^ 2) - Ω ^ 2 * (1 - cos θ ^ 2 + sin θ ^ 2)) *
      sin_sq_add_cos_sq θ + hr
  exact (pow_left_inj₀ (sqrt_nonneg _) hE two_ne_zero).1 h2

/-- **Rotation-sense splitting.** For the same binding energy and `|Ω|`, the resonant fields for
the two senses of rotation differ by exactly `2 B_Ω cos θ`. -/
lemma resonantField_sub {gμ : ℝ} (hgμ : gμ ≠ 0) (E Ω θ : ℝ) :
    Constants.ℏ * resonantLarmor E Ω θ / gμ - Constants.ℏ * resonantLarmor E (-Ω) θ / gμ =
      2 * RotatingFieldSpin.barnettField gμ Ω * cos θ := by
  simp only [resonantLarmor, RotatingFieldSpin.barnettField, neg_sq]
  field_simp
  ring

/-! ## D. Bulk tilt and the stability of the polarized state -/

/-- **Bulk tilt.** Matching the `m = -5` probability `12 sin²(t/2) cos²²(t/2) ≃ 3 t²` of a spin-6
coherent state tilted by `t` to the first-order fraction `(K z ρ / ω_L)²` fixes
`tan t = K z ρ / (√3 ω_L)`. -/
lemma tilt_matching {t a : ℝ} (h : tan t = a / √3) : 3 * tan t ^ 2 = a ^ 2 := by
  rw [h, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- **Halo scale.** Outside the core the flipped amplitude has the single length
`ρ_L = √(ħ / (2 m ω_L))`, at which the kinetic energy equals the Larmor quantum. -/
lemma haloLength {ħ m ωL ρL : ℝ} (hm : m ≠ 0) (hω : ωL ≠ 0) (hħ : ħ ≠ 0)
    (h : ρL ^ 2 = ħ / (2 * m * ωL)) :
    ħ ^ 2 / (2 * m * ρL ^ 2) = ħ * ωL := by
  rw [h]
  field_simp

/-- Strength `(1 - 5 ε_dd / 6) / (1 - ε_dd)` of the inverse-square attraction outside a vortex core
felt by the flipped component. -/
def haloStrength (ε : ℝ) : ℝ := (1 - 5 * ε / 6) / (1 - ε)

/-- For europium the attraction is slightly supercritical, `λ ≈ 1.199`. -/
lemma haloStrength_europium : 1.19 < haloStrength 0.544 ∧ haloStrength 0.544 < 1.2 := by
  norm_num [haloStrength]

/-- **Polarization limit.** The internal field `E_d (-∂_z² φ / n₀)` at the centre, with
`E_d = ε_dd g n₀ / 2` and the curvature `Spheroid.center_curvature`, reverses below
`B_c = E_d (1 - f) / (3 g_F μ_B)`. -/
lemma criticalField_eq (S : Spheroid) {gμ n₀ : ℝ} (hgμ : gμ ≠ 0) (hn : n₀ ≠ 0) (ε g : ℝ) :
    ε * g * n₀ / 2 * (-S.φzz n₀ 0 0 0 / n₀) / gμ = ε * g * n₀ * (1 - S.f) / (6 * gμ) := by
  rw [S.center_curvature]
  field_simp
  ring

/-- **Precession average.** A spin released non-adiabatically precesses about the tilted axis, so
its tilt `θ₀ (1 - cos φ)` swings between `0` and `2 θ₀`; the mean square over a period is
`3 θ₀² / 2`. -/
lemma precession_average (θ₀ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * π), (θ₀ * (1 - cos φ)) ^ 2) / (2 * π) = 3 / 2 * θ₀ ^ 2 := by
  have e : (fun φ => (θ₀ * (1 - cos φ)) ^ 2) =
      fun φ => θ₀ ^ 2 - (2 * θ₀ ^ 2) * cos φ + θ₀ ^ 2 * cos φ ^ 2 := by
    funext φ; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  · simp
    field_simp
    ring
  all_goals first
    | exact intervalIntegrable_const
    | exact (continuous_const.mul continuous_cos).intervalIntegrable _ _
    | exact (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable _ _
    | exact (continuous_const.sub (continuous_const.mul continuous_cos)).intervalIntegrable _ _

/-! ## E. Azimuthal core channel -/

/-- Threshold `c g' n₀ + E_d (1 - f) / 3 - (2 n_z + 1) √(D' K_φ)` of the azimuthal channel along
a vortex of winding `+1`: the contact core depth plus the centre reversal of the internal field,
minus the axial level of stiffness `K_φ = E_d β + c g' n₀ / R_z²`. -/
def coreThreshold (S : Spheroid) (c gn Ed D' : ℝ) (nz : ℕ) : ℝ :=
  c * gn + Ed * (1 - S.f) / 3 -
    SpinCurling.oscillatorLevel D' (Ed * SpinCurling.curvatureZ S + c * gn / S.Rz ^ 2) nz

/-- Successive axial levels of the core channel are spaced by `2 √(D' K_φ)`. -/
lemma coreThreshold_succ (S : Spheroid) (c gn Ed D' : ℝ) (nz : ℕ) :
    coreThreshold S c gn Ed D' nz - coreThreshold S c gn Ed D' (nz + 1) =
      2 * √(D' * (Ed * SpinCurling.curvatureZ S + c * gn / S.Rz ^ 2)) := by
  simp only [coreThreshold, SpinCurling.oscillatorLevel]
  push_cast
  ring

/-- The azimuthal core channel exceeds the uniform curling threshold by the core depth, less
the difference of the zero-point levels of the two wells. -/
lemma coreThreshold_sub_curling (S : Spheroid) (c gn Ed D' : ℝ) :
    coreThreshold S c gn Ed D' 0 - SpinCurling.curlingThreshold S Ed D' =
      c * gn + SpinCurling.wellLevel D' (Ed * SpinCurling.curvatureρ S)
          (Ed * SpinCurling.curvatureZ S) 1 0 0 -
        SpinCurling.oscillatorLevel D' (Ed * SpinCurling.curvatureZ S + c * gn / S.Rz ^ 2) 0 := by
  rw [coreThreshold, SpinCurling.curlingThreshold]
  ring

end ColdAtoms.VortexCoreBarnett
