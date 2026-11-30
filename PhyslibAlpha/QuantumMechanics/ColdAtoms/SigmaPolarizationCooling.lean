/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Physlib.QuantumMechanics.PlanckConstant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!

# Cooling with counterpropagating circular polarizations

The rotating polarization couples atomic orientation and optical coherence.

## i. Overview

In one-dimensional σ⁺–σ⁻ molasses the linear polarization axis rotates in space. Motion
couples the ground-state orientation and coherence for a transition with ground angular
momentum one and excited angular momentum two. We take the low-saturation stationary
optical Bloch equations in the rotating frame from Dalibard and Cohen-Tannoudji (B21).
The parameters are the detuning in linewidths `d = δ/Γ` and the scaled Doppler shift
`u = kv/(Γ s₀)`. The reduction neglects single-photon Doppler shifts against the optical
linewidth and is used near zero velocity. The equations retain the rotation terms
proportional to `u`. Their rational solution yields the linear friction coefficient.

## ii. Key results

- `stationary_iff` solves all five reduced equations for the populations and coherence.
- `force_parts` separates orientation and coherence contributions to the net force.
- `hasDerivAt_force_zero` derives the velocity slope and its independence of intensity.

## iii. Table of contents

- A. Stationary populations and coherence
- B. Force and friction

## iv. References

* J. Dalibard and C. Cohen-Tannoudji, *Laser cooling below the Doppler limit by polarization
  gradients: simple theoretical models*, J. Opt. Soc. Am. B 6, 2023–2045 (1989), equations
  (5.11)–(5.14) and (B21). https://doi.org/10.1364/JOSAB.6.002023
-/

@[expose] public noncomputable section

namespace ColdAtoms.SigmaPolarizationCooling

open Constants

/-! ## A. Stationary populations and coherence -/

/-- Three magnetic-sublevel populations and the real and imaginary parts of the rotating
ground-state coherence between magnetic sublevels `+1` and `-1`. -/
@[ext] structure Response where
  /-- Population of magnetic sublevel `+1`. -/
  plus : ℝ
  /-- Population of magnetic sublevel `0`. -/
  zero : ℝ
  /-- Population of magnetic sublevel `-1`. -/
  minus : ℝ
  /-- Real part of the coherence between the outer sublevels. -/
  re : ℝ
  /-- Imaginary part of the coherence between the outer sublevels. -/
  im : ℝ

/-- Reduced stationary ground-state optical Bloch system. Each row of (B21) is multiplied
by its numerical denominator. -/
def Stationary (d u : ℝ) (s : Response) : Prop :=
  -5 * s.plus + 9 * s.zero + s.minus - 4 * s.re - 12 * d * s.im = 0 ∧
  s.plus + 9 * s.zero - 5 * s.minus - 4 * s.re + 12 * d * s.im = 0 ∧
  s.plus + s.zero + s.minus = 1 ∧
  s.plus + 3 * s.zero + s.minus - 10 * s.re + 48 * u * s.im = 0 ∧
  d * (s.plus - s.minus) - 24 * u * s.re - 5 * s.im = 0

/-- Common positive denominator of the reduced ground-state susceptibilities. -/
def denominator (d u : ℝ) : ℝ := 17 * (4 * d ^ 2 + 5) + 2112 * u ^ 2

private lemma denominator_pos (d u : ℝ) : 0 < denominator d u := by
  unfold denominator
  positivity

/-- The coherence determines the stationary alignment, orientation, and three populations. -/
def response (d u : ℝ) : Response :=
  let i := -60 * u / denominator d u
  let r := (15 + 528 * u * i) / 102
  let z := (2 + 4 * r) / 11
  ⟨(1 - z - 4 * d * i) / 2, z, (1 - z + 4 * d * i) / 2, r, i⟩

lemma response_stationary (d u : ℝ) : Stationary d u (response d u) := by
  have hD := (denominator_pos d u).ne'
  simp only [Stationary, response]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    field_simp [hD]
    unfold denominator
    ring

/-- The polarization rotation produces a unique steady response in the reduced equations. -/
lemma stationary_iff {d u : ℝ} {s : Response} : Stationary d u s ↔ s = response d u := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    have ho : s.plus - s.minus = -4 * d * s.im := by linear_combination (h₂ - h₁) / 6
    have hz : 11 * s.zero = 2 + 4 * s.re := by linarith
    have hr : 102 * s.re = 15 + 528 * u * s.im := by linarith
    have hi : s.im = -60 * u / denominator d u := by
      apply (eq_div_iff (denominator_pos d u).ne').2
      unfold denominator
      linear_combination -17 * h₅ + 17 * d * ho - 4 * u * hr
    ext <;> dsimp [response] <;> rw [← hi] <;> linarith
  · rintro rfl
    exact response_stationary d u

/-! ## B. Force and friction -/

/-- Equation (5.13) in units of `ℏ k Γ s₀ / 2`. The first term describes unequal
radiation pressures, and the second term describes photon redistribution by coherence. -/
def reducedForce (d : ℝ) (s : Response) : ℝ :=
  5 / 6 * (s.plus - s.minus) - 2 / 3 * d * s.im

/-- The orientation and coherence terms in (5.13) supply five sixths and one sixth.
These fractions follow from (B21), which gives `Π₁ − Π₋₁ = -4 d Cᵢ`. The sentence
following (5.14) in the reference gives different fractions. -/
lemma force_parts {d u : ℝ} {s : Response} (hs : Stationary d u s) :
    5 / 6 * (s.plus - s.minus) = 5 / 6 * reducedForce d s ∧
      -(2 / 3) * d * s.im = 1 / 6 * reducedForce d s := by
  obtain ⟨h₁, h₂, _⟩ := hs
  have ho : s.plus - s.minus = -4 * d * s.im := by linear_combination (h₂ - h₁) / 6
  unfold reducedForce
  rw [ho]
  constructor <;> ring

lemma reducedForce_eq (d u : ℝ) :
    reducedForce d (response d u) = 240 * d * u / denominator d u := by
  dsimp [reducedForce, response]
  ring

/-- Mechanical force for wave number `k`, linewidth `Γ`, saturation `s₀` and velocity `v`.
The detuning `d` is in linewidths. -/
def force (d k Γ s₀ v : ℝ) : ℝ :=
  (ℏ : ℝ) * k * Γ * s₀ / 2 * reducedForce d (response d (k * v / (Γ * s₀)))

/-- The friction slope in physical velocity is independent of the weak saturation parameter. -/
lemma hasDerivAt_force_zero (d k : ℝ) {Γ s₀ : ℝ} (hΓ : 0 < Γ) (hs : 0 < s₀) :
    HasDerivAt (force d k Γ s₀) (120 / 17 * ℏ * k ^ 2 * d / (5 + 4 * d ^ 2)) 0 := by
  let c := k / (Γ * s₀)
  have hu : HasDerivAt (fun v : ℝ => c * v) c 0 := by simpa using (hasDerivAt_id 0).const_mul c
  have hD : HasDerivAt (fun v => denominator d (c * v)) 0 0 := by
    dsimp only [denominator]
    simpa using (((hu.pow 2).const_mul 2112).const_add (17 * (4 * d ^ 2 + 5)))
  have hh := (((hu.const_mul (240 * d)).div hD (by simpa using (denominator_pos d 0).ne')).const_mul
    ((ℏ : ℝ) * k * Γ * s₀ / 2))
  convert hh using 1
  · funext v
    simp only [force, reducedForce_eq, show k * v / (Γ * s₀) = c * v by dsimp [c]; ring]
    rfl
  · dsimp [c, denominator]
    have hpos : 0 < 5 + 4 * d ^ 2 := by positivity
    field_simp [hΓ.ne', hs.ne', hpos.ne']
    ring

/-- At red detuning the reduced model removes mechanical energy at each nonzero velocity. -/
lemma force_work_neg {d k Γ s₀ v : ℝ} (hd : d < 0) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 < s₀) (hv : v ≠ 0) : force d k Γ s₀ v * v < 0 := by
  rw [force, reducedForce_eq]
  have hD := denominator_pos d (k * v / (Γ * s₀))
  have hh := ℏ_pos
  have heq : (ℏ : ℝ) * k * Γ * s₀ / 2 * (240 * d * (k * v / (Γ * s₀)) /
      denominator d (k * v / (Γ * s₀))) * v =
      (120 * ℏ * k ^ 2 * v ^ 2 / denominator d (k * v / (Γ * s₀))) * d := by
    field_simp [hΓ.ne', hs.ne', hD.ne']
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (by have := sq_pos_of_ne_zero hv; positivity) hd

end ColdAtoms.SigmaPolarizationCooling
