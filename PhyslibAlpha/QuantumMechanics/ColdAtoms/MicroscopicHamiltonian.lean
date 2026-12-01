/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.IsometricEvolution
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.MicroscopicCollision
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Finite-particle dynamics in Gross–Pitaevskii scaling

Every square-integrable microscopic initial state has a unique normalized forward evolution
when its initial norm is one.

## i. Overview

The free part multiplies the Fourier transform by the phase for the full Laplacian
in `3N` dimensions. The perturbation is the sum of the actual scaled pair potentials
over unordered particle pairs. No projection onto a finite set of orbitals is involved.

## ii. Key results

- `exists_unique_trajectory` constructs the solution of the Duhamel equation and proves
  conservation of its norm at every nonnegative real time.

## iii. Table of contents

- A. The pair Hamiltonian
- B. Mild trajectories

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, Ann. of Math. 172 (2010), 291–370.
-/

@[expose] public noncomputable section

namespace ColdAtoms.MicroscopicHamiltonian

open MeasureTheory GrossPitaevskiiScaling Set
open scoped FourierTransform BoundedContinuousFunction

/-- Euclidean coordinates of a fixed finite number of particles in three dimensions. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

/-- Full position-space microscopic Hilbert space. -/
abbrev State (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

variable {n : ℕ}

/-! ## A. The pair Hamiltonian -/

/-- The position of a specified particle or its dual momentum coordinate. -/
def coord (i : Fin n) (x : Space n) : Position := WithLp.toLp 2 (fun j => x (i, j))

@[fun_prop] lemma continuous_coord (i : Fin n) : Continuous (coord i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j))

/-- Sum of GP-scaled pair interactions over unordered pairs. -/
def totalPotential (n : ℕ) (V : Position →ᵇ ℝ) : Space n →ᵇ ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (n : ℝ) ^ 2 • V.compContinuous
    ⟨fun x => (n : ℝ) • (coord i x - coord j x), by fun_prop⟩

lemma totalPotential_apply (V : Position →ᵇ ℝ) (x : Space n) :
    totalPotential n V x = ∑ i, ∑ j ∈ Finset.Ioi i,
      MicroscopicCollision.scaledPair V n (coord i x - coord j x) := by
  simp [totalPotential, MicroscopicCollision.scaledPair]

lemma multiplier_mem (V : Position →ᵇ ℝ) :
    MemLp (fun x : Space n => -Complex.I * (totalPotential n V x : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound ?_ ‖totalPotential n V‖ (Filter.Eventually.of_forall fun x => ?_)
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (totalPotential n V).continuous)).aestronglyMeasurable
  · simpa using (totalPotential n V).norm_coe_le_norm x

/-- The interaction part of the Schrödinger generator, including its factor `-i`. -/
def interaction (n : ℕ) (V : Position →ᵇ ℝ) : State n →L[ℂ] State n :=
  L2.scalarMultiplier (multiplier_mem V)

private lemma skew (V : Position →ᵇ ℝ) (f : State n) : inner ℝ f (interaction n V f) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [L2.scalarMultiplier_apply_ae (multiplier_mem V) f] with x hx
  change inner ℝ (f x) (interaction n V f x) = 0
  rw [real_inner_eq_re_inner ℂ]
  change interaction n V f x = _ at hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((-Complex.I * (totalPotential n V x : ℂ)) * ((‖f x‖ : ℝ) : ℂ) ^ 2).re = 0
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The physical kinetic energy in the units of the microscopic GP equation. -/
def kinetic (p : Space n) : ℝ := (2 * Real.pi) ^ 2 * ‖p‖ ^ 2

lemma kinetic_measurable (n : ℕ) : Measurable (kinetic (n := n)) := by
  unfold kinetic
  fun_prop

/-- Exact free Schrödinger group in position representation. -/
def free (n : ℕ) (t : ℝ) : State n →L[ℂ] State n :=
  let F := (Lp.fourierTransformₗᵢ (Space n) ℂ).toContinuousLinearEquiv
  F.symm.toContinuousLinearMap ∘L L2.phaseMul volume (kinetic_measurable n) t ∘L
    F.toContinuousLinearMap

private lemma free_apply (t : ℝ) (a : State n) : free n t a =
    (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
      (L2.phaseMul volume (kinetic_measurable n) t ((Lp.fourierTransformₗᵢ (Space n) ℂ) a)) := rfl

lemma free_norm (t : ℝ) (a : State n) : ‖free n t a‖ = ‖a‖ := by
  simp [free_apply, L2.norm_phaseMul_apply]

lemma free_zero (a : State n) : free n 0 a = a := by simp [free_apply]

lemma free_add (s t : ℝ) (a : State n) : free n s (free n t a) = free n (s + t) a := by
  simp [free_apply, L2.phaseMul_add]

lemma free_joint (n : ℕ) : Continuous (fun z : ℝ × State n => free n z.1 z.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun t => (AddMonoidHomClass.isometry_of_norm (free n t) (free_norm t)).lipschitzWith)
    (fun a => (Lp.fourierTransformₗᵢ (Space n) ℂ).symm.continuous.comp
      (L2.continuous_phaseMul (kinetic_measurable n) ((Lp.fourierTransformₗᵢ (Space n) ℂ) a)))

/-! ## B. Mild trajectories -/

/-- Microscopic dynamics of `N` particles with GP-scaled interaction. -/
def dynamics (n : ℕ) (V : Position →ᵇ ℝ) : IsometricEvolution (State n) :=
  ⟨fun t => (free n t).restrictScalars ℝ, (interaction n V).restrictScalars ℝ,
    free_norm, free_zero, free_add, free_joint n⟩

/-- Existence, uniqueness and norm conservation on the full nonnegative time axis for the
microscopic many-body Duhamel equation. -/
lemma exists_unique_trajectory (V : Position →ᵇ ℝ) (a : State n) :
    ∃ u, (dynamics n V).IsMildOn a (Ici 0) u ∧ (∀ t ≥ 0, ‖u t‖ = ‖a‖) ∧
      ∀ w, (dynamics n V).IsMildOn a (Ici 0) w → EqOn u w (Ici 0) := by
  obtain ⟨u, hu, huniq⟩ := (dynamics n V).exists_unique_forward a
  exact ⟨u, hu, fun _ ht => hu.norm_eq_of_skew (skew V) ht, huniq⟩

end ColdAtoms.MicroscopicHamiltonian
