/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarMagnetostriction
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

## ii. Key results

- `coupling_eq` gives the transverse dipolar coupling `-(√3 / 2) ε_dd g n₀ f z ρ e^{-iφ} / D`.
- `coupling_neg_z` and `source_angular` give the parity and angular-momentum selection rules.
- `axialLevel_eq` writes the potential along the core as a harmonic well.
- `axialOscillator_eigenValue_one` and `eigenfunction_one_odd` identify the lowest odd mode.
- `flip_iff_lt_bindingEnergy` is the Barnett threshold `ħ ω_L < E_b`.

## iii. Table of contents

- A. Transverse dipolar coupling and selection rules
- B. Energetics of the flipped core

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

open Real DipolarMagnetostriction QuantumMechanics.OneDimension

/-! ## A. Transverse dipolar coupling and selection rules -/

/-- The lowering combination `∂_z (∂ₓ - i ∂ᵧ) φ` of the Thomas–Fermi potential. -/
lemma lowering_eq (n₀ R Rz f x y z : ℝ) :
    (φxz n₀ R Rz f x z : ℂ) - Complex.I * φyz n₀ R Rz f y z =
      4 * a₄ n₀ R Rz f * z * (x - Complex.I * y) := by
  simp only [φxz, φyz]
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
def coupling (κ n₀ R Rz f ρ φ z : ℝ) : ℂ :=
  √12 / 2 * κ * (4 * a₄ n₀ R Rz f * z * (ρ * Complex.exp (-Complex.I * φ)))

/-- With `g_F μ_B μ₀ μ n₀ = ε_dd g n₀ / 2` the coupling is
`-(√3 / 2) ε_dd g n₀ f z ρ e^{-iφ} / (R² - R_z²)`. -/
lemma coupling_eq {κ ε g n₀ R Rz : ℝ} (hD : R ^ 2 - Rz ^ 2 ≠ 0) (hκ : κ = ε * g / 2)
    (f ρ φ z : ℝ) :
    coupling κ n₀ R Rz f ρ φ z =
      -(√3 / 2) * ε * g * n₀ * f * (z * ρ * Complex.exp (-Complex.I * φ)) /
        (R ^ 2 - Rz ^ 2) := by
  have h12 : √12 = 2 * √3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hD' : ((R ^ 2 - Rz ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  simp only [coupling, a₄, h12, hκ]
  push_cast
  field_simp

/-- The coupling is odd under `z ↦ -z`, so the flipped state is odd along the core. -/
lemma coupling_neg_z (κ n₀ R Rz f ρ φ z : ℝ) :
    coupling κ n₀ R Rz f ρ φ (-z) = -coupling κ n₀ R Rz f ρ φ z := by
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

/-- **Barnett threshold.** A flipped atom in the lowest mode odd along the core lies below the
condensate exactly when `ħ ω_L` is below the binding energy `c μ - 3 ħ √c ω_z / 2`. -/
lemma flip_iff_lt_bindingEnergy {m ωz c : ℝ} (hm : 0 < m) (hωz : 0 < ωz) (hc : 0 < c)
    (μ ℏωL : ℝ) :
    (μ - c * μ + (axialOscillator hm hωz hc).eigenValue 1) - 5 * ℏωL < μ - 6 * ℏωL ↔
      ℏωL < bindingEnergy c μ ωz := by
  rw [flip_below_iff, axialOscillator_eigenValue_one, bindingEnergy]
  constructor <;> intro h <;> linarith

end ColdAtoms.VortexCoreBarnett
