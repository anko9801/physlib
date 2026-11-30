/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Standing-wave optical lattices

The curvature of a sinusoidal lattice sets the level spacing of its local harmonic model.

## i. Overview

For positive lattice depth `V`, the potential is `V sin²(kx)`. Positions are measured
from a minimum. We exhibit a period and compute the derivatives of this potential, and
match the second derivative at the origin to a Physlib harmonic oscillator of mass `m`.
The level spacing is a result about this quadratic model. Energies and momenta use
the same SI convention as Physlib's `Constants.ℏ`.

## ii. Key results

- `potential_periodic` identifies a spatial period of the standing wave.
- `curvature_at_minimum` computes the second derivative at a lattice minimum.
- `oscillator_curvature` matches the quantum oscillator to the optical potential.
- `local_level_spacing` gives the vibrational spacing in terms of the recoil energy.

## iii. Table of contents

- A. Period and curvature of the standing wave
- B. Recoil energy and the local trap spectrum

## iv. References

- W. Zwerger, *Mott-Hubbard transition of cold atoms in optical lattices*,
  section 1, https://arxiv.org/abs/cond-mat/0211314.
-/

@[expose] public noncomputable section

namespace ColdAtoms.OpticalLattice

open Constants QuantumMechanics.OneDimension

/-!
## A. Period and curvature of the standing wave
-/

/-- Potential energy in a one-dimensional optical standing wave of depth `V`. -/
def potential (V k x : ℝ) : ℝ := V * Real.sin (k * x) ^ 2

/-- A lattice translation by half the laser wavelength leaves the potential invariant. -/
lemma potential_periodic (V : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Function.Periodic (potential V k) (Real.pi / k) := by
  intro x
  have h : k * (x + Real.pi / k) = k * x + Real.pi := by field_simp
  simp [potential, h, Real.sin_add_pi]

/-- The origin is a global minimum for nonnegative lattice depth. -/
lemma minimum_at_origin {V : ℝ} (hV : 0 ≤ V) (k x : ℝ) :
    potential V k 0 ≤ potential V k x := by
  simp only [potential, mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  positivity

lemma hasDerivAt_potential (V k x : ℝ) :
    HasDerivAt (potential V k) (V * k * Real.sin (2 * (k * x))) x := by
  have hk := (hasDerivAt_id x).const_mul k
  have hs := (hk.sin.pow 2).const_mul V
  convert hs using 1
  · rfl
  · simp [Real.sin_two_mul]
    ring

/-- The curvature at the origin, computed from the full sinusoidal potential. -/
lemma curvature_at_minimum (V k : ℝ) : deriv (deriv (potential V k)) 0 = 2 * V * k ^ 2 := by
  have h : deriv (potential V k) = fun x => V * k * Real.sin (2 * (k * x)) :=
    funext fun x => (hasDerivAt_potential V k x).deriv
  rw [h]
  have hd := ((((hasDerivAt_id (0 : ℝ)).const_mul k).const_mul 2).sin).const_mul (V * k)
  convert hd.deriv using 1 <;> simp
  ring

/-!
## B. Recoil energy and the local trap spectrum
-/

/-- Kinetic energy of an atom of mass `m` after receiving photon momentum `ℏ k`. -/
def recoilEnergy (m k : ℝ) : ℝ := ((ℏ : ℝ) * k) ^ 2 / (2 * m)

/-- The local quadratic trap, as a Physlib quantum harmonic oscillator. -/
def oscillator (V k m : ℝ) (hV : 0 < V) (hk : 0 < k) (hm : 0 < m) : HarmonicOscillator where
  m := m
  ω := Real.sqrt (2 * V * k ^ 2 / m)
  hm := hm
  hω := Real.sqrt_pos.mpr (by positivity)

/-- Matching the quadratic well gives exactly the curvature at a standing-wave minimum. -/
lemma oscillator_curvature {V k m : ℝ} (hV : 0 < V) (hk : 0 < k) (hm : 0 < m) :
    m * (oscillator V k m hV hk hm).ω ^ 2 = deriv (deriv (potential V k)) 0 := by
  rw [curvature_at_minimum, oscillator, Real.sq_sqrt (by positivity)]
  field_simp

/-- Consecutive eigenvalues of the quadratic trap differ by twice the geometric mean of
the lattice depth and the single-photon recoil energy. -/
lemma local_level_spacing {V k m : ℝ} (hV : 0 < V) (hk : 0 < k) (hm : 0 < m) (n : ℕ) :
    (oscillator V k m hV hk hm).eigenValue (n + 1) - (oscillator V k m hV hk hm).eigenValue n =
      2 * Real.sqrt (V * recoilEnergy m k) := by
  let Q := oscillator V k m hV hk hm
  change Q.eigenValue (n + 1) - Q.eigenValue n = _
  have hgap : Q.eigenValue (n + 1) - Q.eigenValue n = (ℏ : ℝ) * Q.ω := by
    simp only [HarmonicOscillator.eigenValue, Nat.cast_add, Nat.cast_one]
    ring
  rw [hgap]
  have hω : Q.ω ^ 2 = 2 * V * k ^ 2 / m := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ V * recoilEnergy m k := by unfold recoilEnergy; positivity
  have heq : ((ℏ : ℝ) * Q.ω) ^ 2 = (2 * Real.sqrt (V * recoilEnergy m k)) ^ 2 := by
    rw [mul_pow, hω, mul_pow, Real.sq_sqrt hpos, recoilEnergy]
    ring
  have hl := mul_pos ℏ_pos Q.hω
  nlinarith [Real.sqrt_nonneg (V * recoilEnergy m k)]

end ColdAtoms.OpticalLattice
