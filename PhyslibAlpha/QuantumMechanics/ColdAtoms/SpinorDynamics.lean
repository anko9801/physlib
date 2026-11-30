/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
/-!
# Spin exchange in a single-mode spin-1 condensate

Coherent spin mixing preserves the total population and longitudinal magnetization.

## i. Overview

The three spin components share a single spatial mode. Indices `0, 1, 2` refer respectively to
magnetic quantum numbers `+1, 0, −1`. A real diagonal shift on each component describes the
Zeeman energy and population-dependent phase shifts. The coupling `γ` and the shifts are in
angular-frequency units, with their energies divided by `ℏ`. Exchange couples pairs in the
middle component to one atom in each outer component.

From the three nonlinear complex amplitude equations we derive rates `(J, −2J, J)` for the
populations. The two conservation laws hold even with time-dependent real shifts and coupling.

## ii. Key results

- `IsSolutionAt.populationRates` computes the three derivatives from the complex amplitudes.
- `population_and_magnetization_eq` proves both global conservation laws.

## iii. Table of contents

- A. The single-mode equations
- B. Exchange rates and conservation

## iv. References

- W. Zhang, D. Zhou, M.-S. Chang, M. S. Chapman and L. You,
  *Coherent spin mixing dynamics in a spin-1 atomic condensate*, Phys. Rev. A 72, 013602 (2005).
  https://arxiv.org/abs/cond-mat/0502061
-/

@[expose] public noncomputable section

namespace ColdAtoms.SpinorDynamics

open Complex
open scoped ComplexConjugate

/-!
## A. The single-mode equations
-/

/-- Spin-1 amplitudes in the ordered basis `(+1, 0, −1)`. -/
abbrev Spinor := Fin 3 → ℂ

/-- Sum of the three populations. For an initially normalized spinor this is one. -/
def totalPopulation (z : Spinor) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2

/-- Magnetization along the quantization axis, measured in units of spin per particle
when the spinor is normalized. -/
def magnetization (z : Spinor) : ℝ := ‖z 0‖ ^ 2 - ‖z 2‖ ^ 2

/-- Rate of population transfer into either of the outer components. -/
def exchangeRate (γ : ℝ) (z : Spinor) : ℝ :=
  2 * γ * (conj (z 0) * conj (z 2) * z 1 ^ 2).im

/-- The spin-1 mean-field evolution at a fixed time, with real diagonal angular
frequencies `Ω` and spin-exchange angular frequency `γ`. -/
structure IsSolutionAt (Ω : Fin 3 → ℝ) (γ : ℝ) (z : ℝ → Spinor) (t : ℝ) : Prop where
  /-- The `m = +1` component couples to the conjugate of the `m = −1` component. -/
  plus : HasDerivAt (fun s => z s 0)
    (-I * (Ω 0 * z t 0 + γ * z t 1 ^ 2 * conj (z t 2))) t
  /-- Two middle-component atoms participate in each exchange. -/
  middle : HasDerivAt (fun s => z s 1)
    (-I * (Ω 1 * z t 1 + 2 * γ * z t 0 * z t 2 * conj (z t 1))) t
  /-- The `m = −1` component couples to the conjugate of the `m = +1` component. -/
  minus : HasDerivAt (fun s => z s 2)
    (-I * (Ω 2 * z t 2 + γ * z t 1 ^ 2 * conj (z t 0))) t

/-!
## B. Exchange rates and conservation
-/

/-- A real diagonal shift contributes no population change. Only the quadrature of the
complex drive against the amplitude contributes. -/
lemma hasDerivAt_population {f : ℝ → ℂ} {t Ω : ℝ} {drive : ℂ}
    (h : HasDerivAt f (-I * (Ω * f t + drive)) t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * drive).im) t := by
  convert h.norm_sq using 1
  rw [Complex.inner]
  simp [mul_re, mul_im]
  ring

/-- The `+1` and `−1` populations gain the same amount. Twice that amount leaves the
middle component. The sign of the rate depends on the spinor phases. -/
lemma IsSolutionAt.populationRates {Ω : Fin 3 → ℝ} {γ t : ℝ} {z : ℝ → Spinor}
    (h : IsSolutionAt Ω γ z t) :
    HasDerivAt (fun s => ‖z s 0‖ ^ 2) (exchangeRate γ (z t)) t ∧
      HasDerivAt (fun s => ‖z s 1‖ ^ 2) (-2 * exchangeRate γ (z t)) t ∧
      HasDerivAt (fun s => ‖z s 2‖ ^ 2) (exchangeRate γ (z t)) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert hasDerivAt_population h.plus using 1
    simp [exchangeRate, mul_re, mul_im, pow_two]
    ring
  · convert hasDerivAt_population h.middle using 1
    simp [exchangeRate, mul_re, mul_im, pow_two]
    ring
  · convert hasDerivAt_population h.minus using 1
    simp [exchangeRate, mul_re, mul_im, pow_two]
    ring

/-- The total population and longitudinal magnetization both have zero derivative. -/
lemma IsSolutionAt.hasDerivAt_invariants {Ω : Fin 3 → ℝ} {γ t : ℝ} {z : ℝ → Spinor}
    (h : IsSolutionAt Ω γ z t) :
    HasDerivAt (fun s => totalPopulation (z s)) 0 t ∧
      HasDerivAt (fun s => magnetization (z s)) 0 t := by
  obtain ⟨hplus, hmiddle, hminus⟩ := h.populationRates
  constructor
  · convert (hplus.add hmiddle).add hminus using 1
    · rfl
    · ring
  · convert hplus.sub hminus using 1
    · rfl
    · ring

/-- Coherent single-mode spin exchange conserves total population and longitudinal
magnetization between any two times. -/
lemma population_and_magnetization_eq {Ω : ℝ → Fin 3 → ℝ} {γ : ℝ → ℝ} {z : ℝ → Spinor}
    (h : ∀ t, IsSolutionAt (Ω t) (γ t) z t) (t₁ t₂ : ℝ) :
    totalPopulation (z t₁) = totalPopulation (z t₂) ∧
      magnetization (z t₁) = magnetization (z t₂) := by
  have hd (t : ℝ) := (h t).hasDerivAt_invariants
  exact ⟨is_const_of_deriv_eq_zero (fun t => (hd t).1.differentiableAt)
    (fun t => (hd t).1.deriv) t₁ t₂,
    is_const_of_deriv_eq_zero (fun t => (hd t).2.differentiableAt)
      (fun t => (hd t).2.deriv) t₁ t₂⟩

end ColdAtoms.SpinorDynamics
