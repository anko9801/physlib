/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Physlib.QuantumMechanics.PlanckConstant
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!

# Particle continuity for the Gross–Pitaevskii equation

The one-dimensional condensate obeys a local particle-number balance.

## i. Overview

We write the condensate as `ψ = u + i v` and take one spatial coordinate in metres and time in
seconds. The model parameters are a positive atomic mass, a real external potential and a real
contact coupling. The Gross–Pitaevskii equation is imposed on the two time derivatives.
Spatial differentiability is recorded explicitly. Product rules give the local continuity
equation. Integration over a finite interval gives the flux through its two ends. For
continuously differentiable density, matched end currents conserve the number on the interval.

## ii. Key results

- `IsSolutionAt.continuityEquation` gives the local balance of number density and current.
- `integral_densityRate_eq_flux` gives the spatial integral of the local rate of change.
- `particleNumber_eq_of_equal_currents` gives conservation between any two times.
- `isSolutionAt_uniformWave` gives a homogeneous solution in a constant potential.

## iii. Table of contents

- A. Equation, density and current
- B. Particle-number balance
- C. A homogeneous condensate

## iv. References

* L. P. Pitaevskii, *Vortex lines in an imperfect Bose gas*, Soviet Physics JETP 13 (1961),
  451–454. https://www.jetp.ras.ru/cgi-bin/e/index/e/13/2/p451?a=list
-/

@[expose] public section

noncomputable section

namespace ColdAtoms.GrossPitaevskii

open Constants MeasureTheory

/-!

## A. Equation, density and current

-/

/-- Coefficient `ℏ/(2m)` of the spatial second derivative in the time evolution. -/
def kineticCoeff (mass : ℝ) : ℝ := (ℏ : ℝ) / (2 * mass)

/-- Local particle number per unit length for the condensate amplitude `z`. -/
def density (z : ℂ) : ℝ := Complex.normSq z

/-- Angular frequency of the real external plus mean-field potential. -/
def potentialFrequency (coupling potential : ℝ) (z : ℂ) : ℝ :=
  (potential + coupling * density z) / (ℏ : ℝ)

/-- Particle current along the spatial coordinate for a fixed-time wavefunction. -/
def particleCurrent (mass : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℝ :=
  2 * kineticCoeff mass *
    ((ψ x).re * deriv (fun y => (ψ y).im) x - (ψ x).im * deriv (fun y => (ψ y).re) x)

/-- Number of particles in a spatial interval oriented from `a` to `b`. -/
def particleNumber (a b : ℝ) (ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in a..b, density (ψ t x)

/-- The two real equations equivalent to `iℏ ∂ₜψ = −ℏ²/(2m) ∂ₓ²ψ + (V + g|ψ|²)ψ` at a point,
with the regularity needed to differentiate the current. -/
structure IsSolutionAt (mass coupling : ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ)
    (t x : ℝ) : Prop where
  /-- Atomic mass is positive. -/
  mass_pos : 0 < mass
  /-- Spatial differentiability of the real part. -/
  re_space : DifferentiableAt ℝ (fun y => (ψ t y).re) x
  /-- Spatial differentiability of the imaginary part. -/
  im_space : DifferentiableAt ℝ (fun y => (ψ t y).im) x
  /-- Second spatial differentiability of the real part. -/
  re_space₂ : DifferentiableAt ℝ (deriv (fun y => (ψ t y).re)) x
  /-- Second spatial differentiability of the imaginary part. -/
  im_space₂ : DifferentiableAt ℝ (deriv (fun y => (ψ t y).im)) x
  /-- Real-part time evolution. -/
  re_time : HasDerivAt (fun s => (ψ s x).re)
    (-kineticCoeff mass * deriv (deriv (fun y => (ψ t y).im)) x +
      potentialFrequency coupling (V t x) (ψ t x) * (ψ t x).im) t
  /-- Imaginary-part time evolution. -/
  im_time : HasDerivAt (fun s => (ψ s x).im)
    (kineticCoeff mass * deriv (deriv (fun y => (ψ t y).re)) x -
      potentialFrequency coupling (V t x) (ψ t x) * (ψ t x).re) t

/-!

## B. Particle-number balance

-/

variable {mass coupling : ℝ} {V : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} {t x : ℝ}

/-- Only second spatial derivatives contribute to the current gradient. -/
lemma IsSolutionAt.hasDerivAt_particleCurrent (h : IsSolutionAt mass coupling V ψ t x) :
    HasDerivAt (particleCurrent mass (ψ t))
      (2 * kineticCoeff mass * ((ψ t x).re * deriv (deriv (fun y => (ψ t y).im)) x -
        (ψ t x).im * deriv (deriv (fun y => (ψ t y).re)) x)) x := by
  have hj := ((h.re_space.hasDerivAt.mul h.im_space₂.hasDerivAt).sub
    (h.im_space.hasDerivAt.mul h.re_space₂.hasDerivAt)).const_mul (2 * kineticCoeff mass)
  convert hj using 1
  · funext y
    rfl
  · ring

/-- The real potential and contact interaction cancel from the local number balance. -/
lemma IsSolutionAt.continuityEquation (h : IsSolutionAt mass coupling V ψ t x) :
    deriv (fun s => density (ψ s x)) t + deriv (particleCurrent mass (ψ t)) x = 0 := by
  have hρ := (h.re_time.mul h.re_time).add (h.im_time.mul h.im_time)
  change deriv (fun s => (ψ s x).re * (ψ s x).re + (ψ s x).im * (ψ s x).im) t + _ = 0
  erw [hρ.deriv, h.hasDerivAt_particleCurrent.deriv]
  ring

/-- Integrating the local density rate gives incoming minus outgoing current. -/
lemma integral_densityRate_eq_flux (a b : ℝ)
    (h : ∀ x ∈ Set.uIcc a b, IsSolutionAt mass coupling V ψ t x)
    (hi : IntervalIntegrable (deriv (particleCurrent mass (ψ t))) volume a b) :
    (∫ x in a..b, deriv (fun s => density (ψ s x)) t) =
      particleCurrent mass (ψ t) a - particleCurrent mass (ψ t) b := by
  calc
    _ = ∫ x in a..b, -deriv (particleCurrent mass (ψ t)) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      linarith [(h x hx).continuityEquation]
    _ = _ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
        (fun x hx => (h x hx).hasDerivAt_particleCurrent.differentiableAt) hi]
      ring

/-- The time derivative of the number of particles in a finite interval is its net influx. -/
lemma hasDerivAt_particleNumber (a b : ℝ)
    (hρ : ContDiff ℝ 1 (fun q : ℝ × ℝ => density (ψ q.1 q.2)))
    (h : ∀ x ∈ Set.uIcc a b, IsSolutionAt mass coupling V ψ t x)
    (hi : IntervalIntegrable (deriv (particleCurrent mass (ψ t))) volume a b) :
    HasDerivAt (particleNumber a b ψ)
      (particleCurrent mass (ψ t) a - particleCurrent mass (ψ t) b) t := by
  have hF := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun s x => density (ψ s x)) (a := a) (b := b) (x₀ := t)
    Filter.univ_mem hρ.contDiffOn).hasDerivAt
  have hcomm := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry
    |>.intervalIntegral_comp_comm (a := a) (b := b) (μ := volume)
      (fun x => fderiv ℝ (fun s => density (ψ s x)) t)
  rw [← integral_densityRate_eq_flux a b h hi]
  exact hcomm.symm ▸ hF

/-- Equal currents at the two ends conserve particle number between any two times.
Both a reflecting boundary and periodic boundary data can satisfy this flux condition. -/
lemma particleNumber_eq_of_equal_currents (a b : ℝ)
    (hρ : ContDiff ℝ 1 (fun q : ℝ × ℝ => density (ψ q.1 q.2)))
    (h : ∀ t x, x ∈ Set.uIcc a b → IsSolutionAt mass coupling V ψ t x)
    (hi : ∀ t, IntervalIntegrable (deriv (particleCurrent mass (ψ t))) volume a b)
    (hflux : ∀ t, particleCurrent mass (ψ t) a = particleCurrent mass (ψ t) b)
    (t₁ t₂ : ℝ) : particleNumber a b ψ t₁ = particleNumber a b ψ t₂ := by
  have hd (s : ℝ) := hasDerivAt_particleNumber a b hρ (h s) (hi s)
  apply is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
  intro s
  rw [(hd s).deriv, hflux s, sub_self]

/-!

## C. A homogeneous condensate

-/

/-- A spatially uniform amplitude with phase rotating at angular frequency `ω`. -/
def uniformWave (amplitude ω t : ℝ) : ℂ :=
  ⟨amplitude * Real.cos (ω * t), -amplitude * Real.sin (ω * t)⟩

/-- The uniform condensate has exactly the square of its amplitude as its number density. -/
@[simp] lemma density_uniformWave (amplitude ω t : ℝ) :
    density (uniformWave amplitude ω t) = amplitude ^ 2 := by
  rw [density, Complex.normSq_apply]
  dsimp [uniformWave]
  linear_combination amplitude ^ 2 * (Real.sin_sq_add_cos_sq (ω * t))

/-- In a constant potential `V₀`, a uniform mode of amplitude `A` evolves with chemical
potential `V₀ + g A²`. This gives an explicit solution at every spacetime point. -/
lemma isSolutionAt_uniformWave {mass : ℝ} (hm : 0 < mass) (g V₀ A t x : ℝ) :
    IsSolutionAt mass g (fun _ _ => V₀)
      (fun s _ => uniformWave A ((V₀ + g * A ^ 2) / (ℏ : ℝ)) s) t x := by
  let ω := (V₀ + g * A ^ 2) / (ℏ : ℝ)
  change IsSolutionAt mass g (fun _ _ => V₀) (fun s _ => uniformWave A ω s) t x
  have harg : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨hm, differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [potentialFrequency]
    convert harg.cos.const_mul A using 1 <;> dsimp [uniformWave, ω]
    ring
  · simp [potentialFrequency]
    convert harg.sin.const_mul (-A) using 1 <;> dsimp [uniformWave, ω]
    ring

end ColdAtoms.GrossPitaevskii
