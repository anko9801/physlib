/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Elastic s-wave scattering of two atoms

An on-shell amplitude gives the elastic optical theorem and a sharp cross-section bound.

## i. Overview

In a single elastic channel the inverse s-wave amplitude has real part
`q = k cot δ₀` and imaginary part `-k`. The isotropic cross section below uses the
distinguishable-particle convention with relative wave number `k = p/ℏ > 0`. The case
`q = k = 0` is singular in the physical amplitude. The zero-range model sets `q = -1/a`, where
`a` is the scattering length. Purely imaginary momentum is treated separately
through the zero of the continued denominator, so division at a pole is unnecessary.

## ii. Key results

- `optical_theorem` relates the imaginary part to the modulus squared.
- `crossSection_le_unitarity` and `crossSection_eq_unitarity_iff` give the sharp bound.
- `zeroRange_crossSection` gives the scattering-length dependence.
- `exists_bound_pole_iff` characterizes a positive imaginary-momentum pole.

## iii. Table of contents

- A. Elastic scattering and the unitarity bound
- B. The zero-range model

## iv. References

- E. Braaten, M. Kusunoki and D. Zhang, *Scattering Models for Ultracold Atoms*,
  sections 2 and 4, https://arxiv.org/abs/0709.0499.
- W. Ketterle and M. W. Zwierlein, *Making, probing and understanding ultracold
  Fermi gases*, https://arxiv.org/abs/0801.2500.
-/

@[expose] public noncomputable section

namespace ColdAtoms.Scattering

/-!
## A. Elastic scattering and the unitarity bound
-/

/-- On-shell scattering amplitude with real inverse-amplitude parameter `q = k cot δ₀`. -/
def amplitude (q k : ℝ) : ℂ := (⟨q, -k⟩ : ℂ)⁻¹

/-- Angle-integrated elastic s-wave cross section for distinguishable particles. -/
def crossSection (q k : ℝ) : ℝ := 4 * Real.pi * Complex.normSq (amplitude q k)

lemma normSq_amplitude (q k : ℝ) :
    Complex.normSq (amplitude q k) = (q ^ 2 + k ^ 2)⁻¹ := by
  rw [amplitude, Complex.normSq_inv, Complex.normSq_apply]
  congr 1
  change q * q + -k * -k = _
  ring

/-- The algebraic optical theorem, expressing elastic flux conservation at positive wave number. -/
lemma optical_theorem (q k : ℝ) :
    (amplitude q k).im = k * Complex.normSq (amplitude q k) := by
  rw [normSq_amplitude, amplitude, Complex.inv_im, Complex.normSq_apply]
  change - -k / (q * q + -k * -k) = _
  ring

lemma crossSection_eq (q k : ℝ) : crossSection q k = 4 * Real.pi / (q ^ 2 + k ^ 2) := by
  rw [crossSection, normSq_amplitude, div_eq_mul_inv]

/-- A positive relative wave number bounds the elastic cross section in any s-wave channel. -/
lemma crossSection_le_unitarity (q : ℝ) {k : ℝ} (hk : 0 < k) :
    crossSection q k ≤ 4 * Real.pi / k ^ 2 := by
  rw [crossSection_eq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg q])

/-- The elastic bound is attained precisely when the inverse amplitude is purely imaginary. -/
lemma crossSection_eq_unitarity_iff (q : ℝ) {k : ℝ} (hk : 0 < k) :
    crossSection q k = 4 * Real.pi / k ^ 2 ↔ q = 0 := by
  rw [crossSection_eq]
  constructor
  · intro h
    have hden : 0 < q ^ 2 + k ^ 2 := by positivity
    field_simp [hden.ne', hk.ne'] at h
    exact (pow_eq_zero_iff two_ne_zero).mp (by linarith : q ^ 2 = 0)
  · rintro rfl
    simp

/-!
## B. The zero-range model
-/

/-- In the zero-range model the finite scattering length fixes the cross section. -/
lemma zeroRange_crossSection {a : ℝ} (ha : a ≠ 0) (k : ℝ) :
    crossSection (-a⁻¹) k = 4 * Real.pi * a ^ 2 / (1 + (a * k) ^ 2) := by
  rw [crossSection_eq]
  have hden := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)))
    (sq_nonneg k)
  have hden' : 0 < 1 + (a * k) ^ 2 := by positivity
  field_simp [ha, hden.ne', hden'.ne']

/-- A bound-state pole of the zero-range amplitude has `k = iκ` with `κ > 0`.
The continued denominator is `1 + i a k = 1 - a κ`. -/
def IsBoundPole (a κ : ℝ) : Prop := 0 < κ ∧ 1 - a * κ = 0

/-- A positive scattering length gives exactly one bound-state pole. -/
lemma exists_bound_pole_iff (a : ℝ) : (∃! κ, IsBoundPole a κ) ↔ 0 < a := by
  constructor
  · rintro ⟨κ, ⟨hκ, h⟩, _⟩
    by_contra! ha
    linarith [mul_nonpos_of_nonpos_of_nonneg ha hκ.le]
  · intro ha
    refine ⟨a⁻¹, ⟨inv_pos.mpr ha, by simp [ha.ne']⟩, ?_⟩
    rintro κ ⟨_, h⟩
    apply (mul_right_inj' ha.ne').mp
    simpa [ha.ne'] using (show a * κ = 1 by linarith)

end ColdAtoms.Scattering
