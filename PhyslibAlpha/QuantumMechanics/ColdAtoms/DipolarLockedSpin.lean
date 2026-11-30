/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarRotatingField
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous magnetization in an axial dipolar array

Dipolar anisotropy splits the resonant synchronous spin solutions of a rotating-field model.

## i. Overview

Consider a fully magnetized uniform spin profile on a finite array whose bonds lie along the
third axis. We use the spin-precession equation with the total Zeeman and self-consistent
dipolar field. All sites have the same signed total bond weight. This includes a collinear
lattice with translationally invariant boundary conditions. The spin has unit length and the
drive is prescribed, while the dipolar field is computed from the instantaneous magnetization.

## ii. Key results

- `locked_iff` characterizes all synchronous uniform orbits in the prescribed drive plane.
- `resonant_branches` gives explicit necessary and sufficient conditions for such an orbit.
- `tilted_pair_iff` gives the exact drive threshold for two distinct tilted resonant solutions.

## iii. Table of contents

- A. Self-consistent precession
- B. Resonant branch splitting

## iv. References

- S. Yi and H. Pu, *Spontaneous spin textures in dipolar spinor condensates*.
  https://arxiv.org/abs/cond-mat/0606099
- S. Giovanazzi, A. Görlitz and T. Pfau, *Tuning the dipolar interaction in quantum gases*.
  https://doi.org/10.1103/PhysRevLett.89.130401
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarLockedSpin

open DipolarTensor DipolarRotatingField DipolarSpinor Matrix Real

variable {ι : Type*} [Fintype ι]

/-! ## A. Self-consistent precession -/

/-- The collinear array has signed coupling weights including the radial factors. -/
def axialKernel (w : ι → ι → ℝ) (x y : ι) := tensor (w x y) axis

/-- Axial dipole tensor without its radial coupling. -/
def axial (v : Cartesian) : Cartesian := ![-v 0, -v 1, 2 * v 2]

/-- Axial bonds act with transverse multiplier `−c` and longitudinal multiplier `2c`. -/
lemma axial_apply (c : ℝ) (v : Cartesian) : tensor c axis *ᵥ v = c • axial v := by
  rw [tensor_mulVec]
  funext i
  fin_cases i <;> simp [axial, axis, dotProduct, Fin.sum_univ_three]
  ring

private lemma axial_mul (c a b φ : ℝ) :
    tensor c axis *ᵥ orbit a b φ = c • orbit (-a) (2 * b) φ := by
  rw [axial_apply]
  apply congrArg (fun v : Cartesian => c • v)
  funext i
  fin_cases i <;> simp [axial, orbit]

/-- An initially uniform magnetization sees the same dipolar field at each site if all
signed row sums coincide. The longitudinal and transverse shifts have opposite signs. -/
lemma uniform_field (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C) (x : ι)
    (a b φ : ℝ) :
    convolve (axialKernel w) (fun _ => orbit a b φ) x = orbit (-C * a) (2 * C * b) φ := by
  simp only [convolve, axialKernel, axial_mul, ← Finset.sum_smul, hw]
  funext i
  fin_cases i <;> simp [orbit] <;> ring

private lemma total_field (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C) (x : ι)
    (p z a b φ : ℝ) :
    orbit p z φ + convolve (axialKernel w) (fun _ => orbit a b φ) x =
      orbit (p - C * a) (z + 2 * C * b) φ := by
  rw [uniform_field w C hw]
  funext i
  fin_cases i <;> simp [orbit] <;> ring

/-- The magnetization equation at every lattice site, with angular-frequency field units. -/
def IsSpinSolution (w : ι → ι → ℝ) (p z ω : ℝ) (S : ℝ → ι → Cartesian) : Prop :=
  ∀ t x, HasDerivAt (fun s => S s x)
    (crossProduct (orbit p z (ω * t) + convolve (axialKernel w) (S t) x) (S t x)) t

/-- A uniform circular orbit solves the interacting equations exactly when its axial tilt
satisfies the detuning equation with dipolar shift `3 C b`. -/
lemma locked_iff [Nonempty ι] (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (p z ω a b : ℝ) :
    IsSpinSolution w p z ω (fun t _ => orbit a b (ω * t)) ↔
      (z - ω + 3 * C * b) * a = p * b := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty ι›
    have hd := hasDerivAt_pi.mp (h 0 x) 1
    rw [total_field w C hw] at hd
    have hs := (((hasDerivAt_id (0 : ℝ)).const_mul ω).sin.const_mul a)
    have he := hd.unique hs
    change (z + 2 * C * b) * (a * cos (ω * 0)) -
      (p - C * a) * cos (ω * 0) * b = a * (cos (ω * 0) * (ω * 1)) at he
    simp only [mul_zero, cos_zero, mul_one] at he
    linarith only [he]
  · intro h t x
    rw [total_field w C hw]
    simpa using locked_precession (p - C * a) (z + 2 * C * b) ω 0 a b t (by linarith only [h])

/-! ## B. Resonant branch splitting -/

/-- At resonance the normalized, synchronous solutions are equatorial or have fixed
transverse component and one of two opposite axial components. -/
lemma resonant_branches [Nonempty ι] (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (p ω a b : ℝ) (hC : C ≠ 0) (hu : a ^ 2 + b ^ 2 = 1) :
    IsSpinSolution w p ω ω (fun t _ => orbit a b (ω * t)) ↔
      b = 0 ∨ a = p / (3 * C) ∧
        (b = sqrt (1 - a ^ 2) ∨ b = -sqrt (1 - a ^ 2)) := by
  rw [locked_iff w C hw]
  have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
  rw [hsq, Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    by_cases hb : b = 0
    · exact Or.inl hb
    · right
      refine ⟨(eq_div_iff (by positivity : 3 * C ≠ 0)).mpr ?_, ?_⟩
      · apply mul_right_cancel₀ hb
        linarith only [h]
      · rcases le_total 0 b with hpos | hneg
        · exact Or.inl (abs_of_nonneg hpos).symm
        · simp [abs_of_nonpos hneg]
  · rintro (rfl | ⟨ha, _⟩)
    · ring
    · have he := (eq_div_iff (by positivity : 3 * C ≠ 0)).mp ha
      linear_combination b * he

/-- Two distinct off-equatorial synchronous orbits with opposite axial magnetizations
exist exactly below the dipolar threshold. -/
lemma tilted_pair_iff [Nonempty ι] (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (p ω : ℝ) (hC : C ≠ 0) :
    (∃ a b : ℝ, 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧
      IsSpinSolution w p ω ω (fun t _ => orbit a b (ω * t)) ∧
      IsSpinSolution w p ω ω (fun t _ => orbit a (-b) (ω * t))) ↔
      |p| < |3 * C| := by
  have hne : 3 * C ≠ 0 := mul_ne_zero (by norm_num) hC
  have hr : |p / (3 * C)| < 1 ↔ |p| < |3 * C| := by
    rw [abs_div, div_lt_one (abs_pos.mpr hne)]
  constructor
  · rintro ⟨a, b, hb, hu, h, _⟩
    obtain hc | ⟨ha, _⟩ := (resonant_branches w C hw p ω a b hC hu).mp h
    · exact (hb.ne' hc).elim
    · apply hr.mp
      rw [← ha]
      exact abs_lt.mpr ⟨by nlinarith [sq_pos_of_pos hb, sq_nonneg (a - 1)],
        by nlinarith [sq_pos_of_pos hb, sq_nonneg (a + 1)]⟩
  · intro h
    let a := p / (3 * C)
    let b := sqrt (1 - a ^ 2)
    have ha : |a| < 1 := hr.mpr h
    have hpos : 0 < 1 - a ^ 2 := by
      have hplus : 0 < 1 + a := by linarith [(abs_lt.mp ha).1]
      nlinarith [mul_pos (sub_pos.mpr (abs_lt.mp ha).2) hplus]
    have hu : a ^ 2 + b ^ 2 = 1 := by linarith [Real.sq_sqrt hpos.le]
    refine ⟨a, b, Real.sqrt_pos.2 hpos, hu, ?_, ?_⟩
    · exact (resonant_branches w C hw p ω a b hC hu).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact (resonant_branches w C hw p ω a (-b) hC (by simpa using hu)).mpr
        (Or.inr ⟨rfl, Or.inr rfl⟩)

end ColdAtoms.DipolarLockedSpin
