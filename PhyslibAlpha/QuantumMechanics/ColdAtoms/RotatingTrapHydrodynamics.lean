/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quadrupolar flow in a rotating elliptic trap

The stationary Thomas–Fermi equations determine the quadrupolar cubic and its static fold.

## i. Overview

Work in the two-dimensional bulk with trap curvatures `1-ε` and `1+ε`. We use the velocity
potential `-a*x*y`. The density variable absorbs the contact coupling. Bernoulli balance fixes
the two cloud curvatures and the divergence of the corotating flux supplies the remaining
cubic. Positive curvatures are needed for a bounded elliptic cloud. The calculation uses the
Thomas–Fermi equations, which omit the quantum pressure.

## ii. Key results

- `stationary_iff` derives the cubic from the interior steady equations.
- `fold_iff` characterizes a repeated stationary root.
- `equal_height_curvature` classifies a nonzero stationary point at release energy.

## iii. Table of contents

- A. Stationary hydrodynamics
- B. Static fold and release energy

## iv. References

- A. Recati, F. Zambelli and S. Stringari, *Overcritical rotation of a trapped Bose–Einstein
  condensate*. https://arxiv.org/abs/cond-mat/0007152
-/

@[expose] public noncomputable section

namespace ColdAtoms.RotatingTrapHydrodynamics

/-! ## A. Stationary hydrodynamics -/

/-- Density times the contact coupling in the interior of the Thomas–Fermi cloud. -/
def density (μ ε Ω a x y : ℝ) : ℝ :=
  μ - ((1 - ε + a ^ 2 + 2 * Ω * a) * x ^ 2 + (1 + ε + a ^ 2 - 2 * Ω * a) * y ^ 2) / 2

/-- Laboratory velocity is the gradient of `-a*x*y`. Here it is measured relative to the
rotating axes, after subtracting the solid-body velocity. -/
def relativeVelocity (Ω a x y : ℝ) : ℝ × ℝ := ((Ω - a) * y, -(Ω + a) * x)

/-- Stationary Bernoulli expression including the orbital angular momentum term. -/
def bernoulli (μ ε Ω a x y : ℝ) : ℝ :=
  ((-a * y) ^ 2 + (-a * x) ^ 2) / 2 + ((1 - ε) * x ^ 2 + (1 + ε) * y ^ 2) / 2 +
    density μ ε Ω a x y - Ω * (x * (-a * x) - y * (-a * y))

/-- Divergence of density times velocity in the rotating frame. -/
def fluxDivergence (μ ε Ω a x y : ℝ) : ℝ :=
  deriv (fun r => density μ ε Ω a r y * (relativeVelocity Ω a r y).1) x +
    deriv (fun r => density μ ε Ω a x r * (relativeVelocity Ω a x r).2) y

private lemma flux (μ ε Ω a x y : ℝ) :
    fluxDivergence μ ε Ω a x y = 2 * (a ^ 3 + (1 - 2 * Ω ^ 2) * a + ε * Ω) * x * y := by
  unfold fluxDivergence relativeVelocity density
  simp only
  have dx := (((hasDerivAt_id x).pow 2).const_mul (1 - ε + a ^ 2 + 2 * Ω * a)).add_const
    ((1 + ε + a ^ 2 - 2 * Ω * a) * y ^ 2)
  have dy := (((hasDerivAt_id y).pow 2).const_mul (1 + ε + a ^ 2 - 2 * Ω * a)).const_add
    ((1 - ε + a ^ 2 + 2 * Ω * a) * x ^ 2)
  simp only [Pi.pow_apply, id_eq] at dx dy
  rw [(((dx.div_const 2).const_sub μ).mul_const ((Ω - a) * y)).deriv,
    (((dy.div_const 2).const_sub μ).mul_const (-(Ω + a) * x)).deriv]
  ring

/-- Bernoulli balance and vanishing bulk flux divergence hold identically exactly at
a root of the cubic. Density clipping at the cloud edge is outside this bulk statement. -/
lemma stationary_iff (μ ε Ω a : ℝ) :
    (∀ x y, bernoulli μ ε Ω a x y = μ ∧ fluxDivergence μ ε Ω a x y = 0) ↔
      a ^ 3 + (1 - 2 * Ω ^ 2) * a + ε * Ω = 0 := by
  constructor
  · intro h
    have hh := (h 1 1).2
    rw [flux] at hh
    linarith
  · intro h x y
    exact ⟨by unfold bernoulli density; ring, by simp [flux, h]⟩

/-! ## B. Static fold and release energy -/

/-- The primitive of the stationary cubic in the proposed one-coordinate model. -/
def landscape (p q a : ℝ) : ℝ := a ^ 4 / 4 + p * a ^ 2 / 2 + q * a

private lemma slope (p q a : ℝ) : deriv (landscape p q) a = a ^ 3 + p * a + q := by
  have h := ((((hasDerivAt_id a).pow 4).div_const 4).add
    ((((hasDerivAt_id a).pow 2).const_mul p).div_const 2)).add ((hasDerivAt_id a).const_mul q)
  convert h.deriv using 1
  · rfl
  · simp; ring

private lemma curvature (p q a : ℝ) : deriv (deriv (landscape p q)) a = 3 * a ^ 2 + p := by
  simp_rw [show deriv (landscape p q) = fun x => x ^ 3 + p * x + q from funext (slope p q)]
  convert ((((hasDerivAt_id a).pow 3).add ((hasDerivAt_id a).const_mul p)).add_const q).deriv
    using 1
  · rfl
  · simp

/-- The static fold is the discriminant of the stationary cubic. -/
lemma fold_iff {p q : ℝ} (hp : p < 0) :
    (∃ a, deriv (landscape p q) a = 0 ∧ deriv (deriv (landscape p q)) a = 0) ↔
      4 * p ^ 3 + 27 * q ^ 2 = 0 := by
  simp only [slope, curvature]
  constructor
  · rintro ⟨a, h, h'⟩
    have he : p = -3 * a ^ 2 := by linarith
    have hq : q = 2 * a ^ 3 := by rw [he] at h; linarith
    rw [he, hq]
    ring
  · intro h
    refine ⟨-3 * q / (2 * p), ?_, ?_⟩
    · field_simp [hp.ne]
      linear_combination -q * h
    · field_simp [hp.ne]
      linear_combination h

/-- A nonzero stationary point at the release height has strictly positive curvature.
Consequently identifying this height equality with an intervening barrier is invalid. -/
lemma equal_height_curvature {p q a : ℝ} (hp : p < 0) (ha : a ≠ 0)
    (hs : deriv (landscape p q) a = 0) (he : landscape p q a = landscape p q 0) :
    3 * a ^ 2 = -2 * p ∧ 27 * q ^ 2 = -2 * p ^ 3 ∧
      deriv (deriv (landscape p q)) a = -p ∧ 0 < deriv (deriv (landscape p q)) a := by
  rw [slope] at hs
  simp [landscape] at he
  have h₁ : a * (3 * a ^ 2 + 2 * p) = 0 := by
    apply (mul_left_inj' ha).mp
    linear_combination 4 * a * hs - 4 * he
  rcases mul_eq_zero.mp h₁ with h | h
  · contradiction
  have hq : q = -p * a / 3 := by linear_combination hs - a / 3 * h
  rw [curvature, hq]
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  linear_combination p ^ 2 * h

/-- Exact existence criterion for a nonzero stationary point at the release height. -/
lemma equal_height_iff {p q : ℝ} (hp : p < 0) :
    (∃ a ≠ 0, deriv (landscape p q) a = 0 ∧ landscape p q a = landscape p q 0) ↔
      27 * q ^ 2 = -2 * p ^ 3 := by
  constructor
  · rintro ⟨a, ha, hs, he⟩
    exact (equal_height_curvature hp ha hs he).2.1
  · intro h
    have hq : q ≠ 0 := by
      rintro rfl
      nlinarith [mul_neg_of_neg_of_pos hp (sq_pos_of_ne_zero hp.ne)]
    let a := -3 * q / p
    have h₁ : a * p = -3 * q := by dsimp [a]; field_simp [hp.ne]
    have h₂ : 3 * a ^ 2 = -2 * p := by
      dsimp [a]
      field_simp [hp.ne]
      linear_combination h
    refine ⟨a, div_ne_zero (mul_ne_zero (by norm_num) hq) hp.ne, ?_, ?_⟩
    · rw [slope]
      linear_combination a / 3 * h₂ + h₁ / 3
    · simp only [landscape]
      linear_combination a ^ 2 / 12 * h₂ + a / 3 * h₁

end ColdAtoms.RotatingTrapHydrodynamics
