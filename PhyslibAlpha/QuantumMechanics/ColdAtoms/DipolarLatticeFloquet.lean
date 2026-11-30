/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarZeemanFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Floquet multipliers of dipolar spin waves on an axial array

An exact two-dimensional propagator gives all multipliers of each equatorial spin-wave mode.

## i. Overview

The frame corotates with the bias field. It returns to its initial orientation after a full
turn. A spatial eigenprofile of the coupling matrix reduces the variation of the actual torque
to two tangent coordinates. The square of the characteristic exponent can have either sign.
At the threshold the propagator can have a Jordan block.

## ii. Key results

- `mode_evolution` gives the solution through arbitrary complexified tangent data.
- `equatorial_floquet` identifies the two multipliers of a dipolar coupling eigenprofile.
- `net_energy_rate` bounds the long-time net absorption of the finite nonlinear spin array.

## iii. Table of contents

- A. The exact mode propagator
- B. Energy of the nonlinear array

## iv. References

- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://arxiv.org/abs/1906.06115
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarLatticeFloquet

open DipolarTensor DipolarSpinor DipolarLockedSpin DipolarLatticeSpinModes
open DipolarUniformSpinStability DipolarRotatingField Matrix Set Metric
open scoped Topology

/-! ## A. The exact mode propagator -/

/-- Coefficient of the identity in the exponential of the tangent generator. -/
def evenPart (s : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp (s * t) + Complex.exp (-s * t)) / 2

/-- Coefficient of the generator, including the nilpotent limit at zero exponent. -/
def oddPart (s : ℂ) (t : ℝ) : ℂ :=
  if s = 0 then (t : ℂ) else (Complex.exp (s * t) - Complex.exp (-s * t)) / (2 * s)

/-- Time evolution of the tangent coordinates when `s² = -A*B`. -/
def modeMatrix (A B : ℝ) (s : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![evenPart s t, -(A : ℂ) * oddPart s t; (B : ℂ) * oddPart s t, evenPart s t]

private lemma rates (s : ℂ) (t : ℝ) :
    HasDerivAt (evenPart s) (s ^ 2 * oddPart s t) t ∧
      HasDerivAt (oddPart s) (evenPart s t) t := by
  have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  by_cases hs : s = 0
  · subst s
    rw [show evenPart 0 = fun _ => 1 by funext x; simp [evenPart],
      show oddPart 0 = fun x : ℝ => (x : ℂ) by funext x; simp [oddPart]]
    simpa using And.intro (hasDerivAt_const t (1 : ℂ)) ht
  · have h (z : ℂ) := (ht.const_mul z).cexp
    constructor
    · apply (((h s).add (h (-s))).div_const 2).congr_deriv
      simp [oddPart, hs]; field_simp; ring
    · rw [show oddPart s = fun x : ℝ => (Complex.exp (s * x) - Complex.exp (-s * x)) / (2 * s) by
        funext x; simp [oddPart, hs]]
      apply (((h s).sub (h (-s))).div_const (2 * s)).congr_deriv
      simp [evenPart]; field_simp

/-- The matrix solves the linearized spin equation for arbitrary initial mode amplitudes. -/
lemma mode_evolution (A B : ℝ) (s : ℂ) (hs : s ^ 2 = -(A : ℂ) * B) (z : Fin 2 → ℂ) :
    modeMatrix A B s 0 *ᵥ z = z ∧ ∀ t, HasDerivAt (fun r => modeMatrix A B s r *ᵥ z)
      (!![0, -(A : ℂ); (B : ℂ), 0] *ᵥ (modeMatrix A B s t *ᵥ z)) t := by
  refine ⟨?_, fun t => ?_⟩
  · ext i
    fin_cases i <;> simp [modeMatrix, oddPart, evenPart, mulVec, dotProduct, Fin.sum_univ_two]
  · obtain ⟨he, ho⟩ := rates s t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert (he.mul_const (z 0)).add ((ho.const_mul (-(A : ℂ))).mul_const (z 1)) using 1
      · simp [modeMatrix, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_def]
      · simp [modeMatrix, mulVec, dotProduct, Fin.sum_univ_two, hs]; ring
    · convert ((ho.const_mul (B : ℂ)).mul_const (z 0)).add (he.mul_const (z 1)) using 1
      · simp [modeMatrix, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_def]
      · simp [modeMatrix, mulVec, dotProduct, Fin.sum_univ_two, hs]; ring

private lemma spectrum_mode (A B P : ℝ) (s z : ℂ) (hs : s ^ 2 = -(A : ℂ) * B) :
    z ∈ spectrum ℂ (modeMatrix A B s P) ↔ z = Complex.exp (s * P) ∨ z = Complex.exp (-s * P) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hd : (Matrix.scalar _ z - modeMatrix A B s P).det =
      (z - Complex.exp (s * P)) * (z - Complex.exp (-s * P)) := by
    rw [Matrix.det_fin_two]
    change (z - evenPart s P) * (z - evenPart s P) -
      (0 - -(A : ℂ) * oddPart s P) * (0 - (B : ℂ) * oddPart s P) = _
    by_cases h : s = 0
    · subst s
      simp at hs
      rcases hs with rfl | rfl <;> simp [evenPart, oddPart]
    · simp [evenPart, oddPart, h]
      field_simp [h]
      linear_combination (Complex.exp (s * P) - Complex.exp (-(s * P))) ^ 2 * hs
  rw [hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- On the equatorial synchronous branch the actual spatial torque derivative and the
spectrum of its tangent propagator use the same two coefficients. For a full turn, `P`
is the field period. The result includes the zero-exponent threshold. -/
lemma equatorial_floquet {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (C p D P : ℝ)
    (hw : ∀ x, ∑ y, w x y = C) (f : ι → ℝ) (hf : Eigenprofile w D f) (hn : ∃ x, f x ≠ 0)
    (s : ℂ)
    (hs : s ^ 2 = -((p - C + D : ℝ) : ℂ) * (p - C - 2 * D : ℝ)) :
    let A := p - C + D
    let B := p - C - 2 * D
    (∃ x, f x • tangent 1 0 1 0 ≠ 0) ∧
    (∀ (ξ η : ℝ) x, HasDerivAt (fun ε : ℝ => siteTorque w p
        (fun y => ![1, 0, 0] + ε • (f y • tangent 1 0 ξ η)) x)
      (f x • tangent 1 0 (-A * η) (B * ξ)) 0) ∧
    ∀ z, z ∈ spectrum ℂ (modeMatrix A B s P) ↔
      z = Complex.exp (s * P) ∨ z = Complex.exp (-s * P) := by
  obtain ⟨x, hx⟩ := hn
  refine ⟨⟨x, fun he => hx ?_⟩, equatorial_mode w C p hw hf, fun z => spectrum_mode _ _ _ _ z hs⟩
  simpa [tangent] using congrFun he 2

/-- At every full turn the laboratory tangent vector and its corotating coordinates
have the same Cartesian components. This is the stroboscopic identification used by the
mode spectrum, including for spatially nonuniform eigenprofiles. -/
lemma full_turn_coordinates {ω P : ℝ} (h : ω * P = 2 * Real.pi) (n : ℕ) (v : Cartesian) :
    rotate (ω * (n * P)) v = v := by
  rw [show ω * (n * P) = (n : ℝ) * (2 * Real.pi) by rw [← h]; ring]
  funext i
  have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  fin_cases i <;> simp [rotate, hs]

/-! ## B. Energy of the nonlinear array -/

/-- Zeeman plus dipolar energy for a fixed instantaneous field; physical interaction
energy uses reciprocal weights and counts each bond with a factor of one half. -/
def arrayEnergy {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (b : Cartesian) (S : ι → Cartesian) :
    ℝ := (∑ x, b ⬝ᵥ S x) + interactionEnergy (axialKernel w) S

/-- The total nonlinear spin energy gained per unit time tends to zero at full periods
for any global normalized array solution. Finite amplification of a tangent mode is compatible
with this bound, which uses compactness of the finite spin configuration space. -/
lemma net_energy_rate {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (p z ω P : ℝ) (hP : 0 < P)
    (hp : Function.Periodic (fun t : ℝ => orbit p z (ω * t)) P) {S : ℝ → ι → Cartesian}
    (hS : IsSpinSolution w p z ω S) (h₀ : ∀ x, S 0 x ⬝ᵥ S 0 x = 1) :
    Filter.Tendsto (fun n : ℕ => (arrayEnergy w (orbit p z (ω * (n * P))) (S (n * P)) -
      arrayEnergy w (orbit p z 0) (S 0)) / (n * P)) Filter.atTop (𝓝 0) := by
  let E (u : ι → Cartesian) := arrayEnergy w (orbit p z 0) u - arrayEnergy w (orbit p z 0) (S 0)
  have hc : Continuous E := by
    unfold E arrayEnergy interactionEnergy pairing convolve
    simp only [mulVec, dotProduct, Finset.sum_apply]
    fun_prop
  have hu (t : ℝ) (x : ι) : S t x ⬝ᵥ S t x = 1 := by
    have hd (s : ℝ) := hS s x
    have h (s : ℝ) : HasDerivAt (fun r => S r x ⬝ᵥ S r x) 0 s := by
      have d := hasDerivAt_pi.mp (hd s)
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      convert (((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2) using 1
      simp [cross_apply]; ring
    exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0).trans (h₀ x)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ι → Cartesian) 1).exists_bound_of_continuousOn
    hc.continuousOn
  have h (t : ℝ) : |E (S t)| ≤ M := hM _ (mem_closedBall_zero_iff.mpr
    (DipolarLatticeFlow.unit_norm_le _ (hu t)))
  have he (n : ℕ) : orbit p z (ω * ((n : ℝ) * P)) = orbit p z 0 := by
    simpa [nsmul_eq_mul] using (hp.nsmul n) 0
  simp only [he]
  exact tendsto_bdd_div_atTop_nhds_zero (Filter.Eventually.of_forall fun n => (abs_le.mp (h _)).1)
    (Filter.Eventually.of_forall fun n => (abs_le.mp (h _)).2)
    (Filter.Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop)

/-- At resonance the bounded-energy conclusion holds along a global nonlinear laboratory
trajectory for every unit-spin initial configuration. -/
lemma exists_zero_net_rate {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (p ω P : ℝ) (hP : 0 < P)
    (hp : Function.Periodic (fun t : ℝ => orbit p ω (ω * t)) P) (a : ι → Cartesian)
    (ha : ∀ x, a x ⬝ᵥ a x = 1) :
    ∃ S : ℝ → ι → Cartesian, S 0 = a ∧ IsSpinSolution w p ω ω S ∧
      Filter.Tendsto (fun n : ℕ => (arrayEnergy w (orbit p ω (ω * (n * P))) (S (n * P)) -
        arrayEnergy w (orbit p ω 0) a) / (n * P)) Filter.atTop (𝓝 0) := by
  obtain ⟨S, ⟨hi, hs⟩, _⟩ := DipolarLatticeFlow.exists_unique_laboratory_flow w p ω a ha
  exact ⟨S, hi, hs, by simpa only [hi] using net_energy_rate w p ω ω P hP hp hs (hi ▸ ha)⟩

end ColdAtoms.DipolarLatticeFloquet
