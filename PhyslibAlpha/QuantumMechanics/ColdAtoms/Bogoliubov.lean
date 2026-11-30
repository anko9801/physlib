/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Bogoliubov dispersion in a homogeneous condensate

The linearized two-mode model gives the excitation energies and the Landau velocity.

## i. Overview

For a homogeneous Bose condensate with a contact interaction the mean-field energy is
`μ = g n₀`. For free-particle kinetic energy `ε`, the Bogoliubov matrix acting on particle
and hole amplitudes has diagonal entries `±(ε + μ)` and off-diagonal entries `±μ`.
Its characteristic determinant gives a pair of stable energies for repulsive interactions.
For attractive interactions some momenta instead admit no real energy root.

Taking momentum `p > 0` and `ε = p²/(2m)`, the positive-branch phase velocity tends to
`√(μ/m)` as `p` decreases to zero. The same speed is the greatest lower bound of `E(p)/p`
in this model, the spectral quantity in Landau's criterion.

## ii. Key results

- `mem_spectrum_modeMatrix_iff` identifies both real branches of the dispersion.
- `notMem_spectrum_of_unstable` identifies a band with no real energy.
- `tendsto_phaseVelocity` gives the sound speed in the low-momentum limit.
- `isGLB_phaseVelocity` proves sharpness of the spectral Landau bound.
- `tendsto_energy_div_kinetic` gives the free-particle limit at high kinetic energy.

## iii. Table of contents

- A. The two-mode spectrum
- B. Momentum dependence and the Landau velocity

## iv. References

* N. Bogoliubov, *On the theory of superfluidity*, J. Phys. (USSR) 11 (1947), 23–32.
  https://www.ufn.ru/pdf/jphysussr/1947/11_1/3jphysussr19471101.pdf
-/

@[expose] public section

noncomputable section

namespace ColdAtoms.Bogoliubov

open Filter Set
open scoped NNReal Topology

/-!

## A. The two-mode spectrum

-/

/-- Bogoliubov matrix in the particle and hole amplitude basis at kinetic energy `ε`.
The background contact energy is `μ = g n₀`. -/
def modeMatrix (ε μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ε + μ, μ; -μ, -(ε + μ)]

/-- Nonnegative excitation energy in the stable region `0 ≤ ε(ε + 2μ)`. -/
def energy (ε μ : ℝ) : ℝ := Real.sqrt (ε * (ε + 2 * μ))

/-- The characteristic determinant includes the anomalous off-diagonal coupling. -/
lemma det_sub_modeMatrix (ε μ E : ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - modeMatrix ε μ).det = E ^ 2 - ε * (ε + 2 * μ) := by
  simp [Matrix.det_fin_two, modeMatrix]
  ring

/-- A real excitation belongs to the matrix spectrum exactly when it obeys the squared
Bogoliubov dispersion relation. -/
lemma mem_spectrum_iff_sq (ε μ E : ℝ) :
    E ∈ spectrum ℝ (modeMatrix ε μ) ↔ E ^ 2 = ε * (ε + 2 * μ) := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_modeMatrix, sub_eq_zero]

/-- When the squared energy is nonnegative the real spectrum consists exactly of `±E`. -/
lemma mem_spectrum_modeMatrix_iff {ε μ : ℝ} (h : 0 ≤ ε * (ε + 2 * μ)) (E : ℝ) :
    E ∈ spectrum ℝ (modeMatrix ε μ) ↔ E = energy ε μ ∨ E = -energy ε μ := by
  have hsq : energy ε μ ^ 2 = ε * (ε + 2 * μ) := Real.sq_sqrt h
  rw [mem_spectrum_iff_sq, ← hsq]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- In the attractive instability band `0 < ε < −2μ` there is no real energy root. -/
lemma notMem_spectrum_of_unstable {ε μ : ℝ} (hε : 0 < ε) (hband : ε < -2 * μ) (E : ℝ) :
    E ∉ spectrum ℝ (modeMatrix ε μ) := by
  rw [mem_spectrum_iff_sq]
  have hneg : ε * (ε + 2 * μ) < 0 := mul_neg_of_pos_of_neg hε (by linarith)
  linarith [sq_nonneg E]

/-!

## B. Momentum dependence and the Landau velocity

-/

/-- Free-particle kinetic energy for momentum `p` and atomic mass `mass`. -/
def kineticEnergy (mass p : ℝ) : ℝ := p ^ 2 / (2 * mass)

/-- Positive-branch excitation energy divided by momentum, evaluated for `p > 0`. -/
def phaseVelocity (mass : ℝ) (μ : ℝ≥0) (p : ℝ) : ℝ := energy (kineticEnergy mass p) μ / p

/-- The small-momentum phase velocity after cancelling one factor of momentum. -/
lemma phaseVelocity_eq_sqrt {mass p : ℝ} (hm : 0 < mass) (hp : 0 < p) (μ : ℝ≥0) :
    phaseVelocity mass μ p = Real.sqrt (μ / mass + (p / (2 * mass)) ^ 2) := by
  have h : kineticEnergy mass p * (kineticEnergy mass p + 2 * (μ : ℝ)) =
      p ^ 2 * ((μ : ℝ) / mass + (p / (2 * mass)) ^ 2) := by
    unfold kineticEnergy
    field_simp [hm.ne']
    ring
  rw [phaseVelocity, energy, h, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  field_simp

/-- In a repulsive or free gas the phase velocity at finite momentum is bounded below by
the speed of sound. -/
lemma soundSpeed_lt_phaseVelocity {mass p : ℝ} {μ : ℝ≥0} (hm : 0 < mass) (hp : 0 < p) :
    Real.sqrt (μ / mass) < phaseVelocity mass μ p := by
  rw [phaseVelocity_eq_sqrt hm hp]
  exact Real.sqrt_lt_sqrt (div_nonneg μ.property hm.le) (lt_add_of_pos_right _ (by positivity))

/-- The phase velocity approaches the sound speed at small positive momentum. -/
lemma tendsto_phaseVelocity {mass : ℝ} {μ : ℝ≥0} (hm : 0 < mass) :
    Tendsto (phaseVelocity mass μ) (𝓝[>] 0) (𝓝 (Real.sqrt (μ / mass))) := by
  have hc : Continuous (fun p : ℝ => Real.sqrt (μ / mass + (p / (2 * mass)) ^ 2)) := by
    fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim : Tendsto (fun p : ℝ => Real.sqrt (μ / mass + (p / (2 * mass)) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.sqrt (μ / mass))) := by simpa using h0
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun p hp =>
    (phaseVelocity_eq_sqrt hm hp μ).symm)

/-- On the stable repulsive branch, the Landau speed is the infimum of the phase velocities
over strictly positive momenta. For `μ = 0` this also gives the ideal-gas value zero. -/
lemma isGLB_phaseVelocity {mass : ℝ} {μ : ℝ≥0} (hm : 0 < mass) :
    IsGLB (phaseVelocity mass μ '' Ioi 0) (Real.sqrt (μ / mass)) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact (soundSpeed_lt_phaseVelocity hm hp).le
  · intro b hb
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_phaseVelocity hm)
      (eventually_nhdsWithin_of_forall fun p hp => hb ⟨p, hp, rfl⟩)

/-- At energies large compared with a fixed contact shift, the excitation energy is
asymptotic to the kinetic energy of a free atom. -/
lemma tendsto_energy_div_kinetic (μ : ℝ) :
    Tendsto (fun ε => energy ε μ / ε) atTop (𝓝 1) := by
  have hbase : Tendsto (fun ε : ℝ => 1 + (2 * μ) / ε) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul (2 * μ))
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt (1 + (2 * μ) / ε)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hbase
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  have hfac : ε * (ε + 2 * μ) = ε ^ 2 * (1 + (2 * μ) / ε) := by
    field_simp
  rw [energy, hfac, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  field_simp

end ColdAtoms.Bogoliubov
