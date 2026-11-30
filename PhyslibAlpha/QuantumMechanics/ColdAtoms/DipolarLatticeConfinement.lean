/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarLatticeSpinModes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nonlinear confinement on a driven dipolar array

A conserved sum of squares controls finite, spatially nonuniform spin perturbations.

## i. Overview

In the rotating frame of a resonant axial array, combine the energy with the conserved
spin lengths and center the resulting expression at a tilted synchronous branch. It is a sum
of nonnegative bond terms for reciprocal nonnegative weights. This gives a direct estimate
at each site without projecting the perturbation onto individual spin waves.

## ii. Key results

- `deficit_conserved` proves conservation along the full nonlinear array precession.
- `lattice_confinement` keeps the spin at every site on the chosen tilted branch.

## iii. Table of contents

- A. Conserved energy deficit
- B. Bounds on spatial perturbations

## iv. References

- S. Yi and H. Pu, *Spontaneous spin textures in dipolar spinor condensates*.
  https://arxiv.org/abs/cond-mat/0606099
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarLatticeConfinement

open DipolarTensor DipolarSpinor DipolarLockedSpin
open DipolarUniformSpinStability DipolarLatticeSpinModes
open Matrix

variable {ι : Type*} [Fintype ι]

/-! ## A. Conserved energy deficit -/

/-- Positive bond form about a synchronous state with transverse component `a`. -/
def bondCost (a : ℝ) (m n : Cartesian) : ℝ :=
  (transverseDistanceSq a m + transverseDistanceSq a n +
    (m 0 + n 0 - 2 * a) ^ 2 + (m 1 + n 1) ^ 2 + 2 * (m 2 - n 2) ^ 2) / 4

/-- Energy deficit augmented by the conserved on-site spin lengths. It vanishes on either
uniform tilted branch. The use of ordered pairs is included in the bond normalization. -/
def deficit (w : ι → ι → ℝ) (a : ℝ) (S : ι → Cartesian) :=
  ∑ x, ∑ y, w x y * bondCost a (S x) (S y)

private def gradient (a : ℝ) (m n : Cartesian) : Cartesian :=
  (2 : ℝ) • m - ![3 * a, 0, 0] - axial n

private lemma bond_derivative (a t : ℝ) {m n : ℝ → Cartesian} {v u : Cartesian}
    (hm : HasDerivAt m v t) (hn : HasDerivAt n u t) :
    HasDerivAt (fun s => bondCost a (m s) (n s))
      ((gradient a (m t) (n t) ⬝ᵥ v + gradient a (n t) (m t) ⬝ᵥ u) / 2) t := by
  have h := hasDerivAt_pi.mp hm
  have k := hasDerivAt_pi.mp hn
  have hR := (((h 0).sub_const a).pow 2).add ((h 1).pow 2)
  have kR := (((k 0).sub_const a).pow 2).add ((k 1).pow 2)
  have hx := (((h 0).add (k 0)).sub_const (2 * a)).pow 2
  have hy := ((h 1).add (k 1)).pow 2
  have hz := (((h 2).sub (k 2)).pow 2).const_mul 2
  convert (((((hR.add kR).add hx).add hy).add hz).div_const 4) using 1
  · rfl
  · simp [gradient, axial, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
    ring

private lemma gradient_sum (w : ι → ι → ℝ) (C a : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (S : ι → Cartesian) (x : ι) :
    ∑ y, w x y • gradient a (S x) (S y) =
      (2 * C) • S x - (![3 * C * a, 0, 0] + convolve (axialKernel w) S x) := by
  simp only [gradient, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw,
    convolve, axialKernel, axial_apply]
  funext i
  fin_cases i <;> simp [smul_smul, vecHead, vecTail, Finset.sum_apply, mul_comm C 2]
  ring

private lemma zero_work (w : ι → ι → ℝ) (C a : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (S : ι → Cartesian) (x : ι) :
    ∑ y, w x y * (gradient a (S x) (S y) ⬝ᵥ siteTorque w (3 * C * a) S x) = 0 := by
  simp_rw [← smul_eq_mul, ← smul_dotProduct, ← sum_dotProduct]
  rw [gradient_sum w C a hw, siteTorque, sub_dotProduct, smul_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, crossProduct, vecHead, vecTail]
  ring

private lemma symmetric_sum (w : ι → ι → ℝ) (hs : ∀ x y, w x y = w y x) (g : ι → ι → ℝ) :
    ∑ x, ∑ y, w x y * ((g x y + g y x) / 2) = ∑ x, ∑ y, w x y * g x y := by
  have hswap : ∑ x, ∑ y, w x y * g y x = ∑ x, ∑ y, w x y * g x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]
  have hterm (x y : ι) : w x y * ((g x y + g y x) / 2) =
      (w x y * g x y + w x y * g y x) / 2 := by ring
  simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hswap]
  ring

/-- Conservation of the bond energy deficit for the nonlinear lattice dynamics. -/
lemma deficit_conserved (w : ι → ι → ℝ) (C a : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (hs : ∀ x y, w x y = w y x) (S : ℝ → ι → Cartesian)
    (hS : ∀ t x, HasDerivAt (fun s => S s x) (siteTorque w (3 * C * a) (S t) x) t) (t : ℝ) :
    deficit w a (S t) = deficit w a (S 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r => deficit w a (S r)) 0 s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
        (bond_derivative a s (hS s x) (hS s y)).const_mul (w x y)
    convert h using 1
    · rfl
    · rw [symmetric_sum w hs (fun x y => gradient a (S s x) (S s y) ⬝ᵥ
        siteTorque w (3 * C * a) (S s) x)]
      simp only [zero_work w C a hw, Finset.sum_const_zero]
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-! ## B. Bounds on spatial perturbations -/

private lemma site_bound (w : ι → ι → ℝ) (C a : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (hw₀ : ∀ x y, 0 ≤ w x y) (S : ι → Cartesian) (x : ι) :
    C * (transverseDistanceSq a (S x) / 4) ≤ deficit w a S := by
  have hn (m n : Cartesian) : transverseDistanceSq a m / 4 ≤ bondCost a m n := by
    unfold bondCost transverseDistanceSq
    nlinarith only [sq_nonneg (n 0 - a), sq_nonneg (n 1), sq_nonneg (m 0 + n 0 - 2 * a),
      sq_nonneg (m 1 + n 1), sq_nonneg (m 2 - n 2)]
  rw [← hw x, Finset.sum_mul]
  refine (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hn (S x) (S y)) (hw₀ x y)).trans ?_
  exact Finset.single_le_sum (f := fun z => ∑ y, w z y * bondCost a (S z) (S y))
    (fun z _ => Finset.sum_nonneg fun y _ => mul_nonneg (hw₀ z y)
      ((by unfold transverseDistanceSq; positivity : 0 ≤ transverseDistanceSq a (S z) / 4).trans
        (hn (S z) (S y)))) (Finset.mem_univ x)

private lemma site_length (w : ι → ι → ℝ) (p : ℝ) (S : ℝ → ι → Cartesian)
    (hS : ∀ t x, HasDerivAt (fun s => S s x) (siteTorque w p (S t) x) t) (t : ℝ) (x : ι) :
    S t x ⬝ᵥ S t x = S 0 x ⬝ᵥ S 0 x := by
  have hd (s : ℝ) : HasDerivAt (fun r => S r x ⬝ᵥ S r x) 0 s := by
    have h := hasDerivAt_pi.mp (hS s x)
    simp only [dotProduct, Fin.sum_univ_three, ← sq]
    convert (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2) using 1
    simp [siteTorque, crossProduct, vecHead, vecTail]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Nonlinear confinement at every site for reciprocal nonnegative axial couplings.
A small initial global deficit allows arbitrary spatial perturbations and excludes branch
switching. The signed axial and transverse estimates hold at every time of a global trajectory. -/
lemma lattice_confinement (w : ι → ι → ℝ) (C a b r : ℝ) (S : ℝ → ι → Cartesian)
    (hw : ∀ x, ∑ y, w x y = C) (hs : ∀ x y, w x y = w y x) (hw₀ : ∀ x y, 0 ≤ w x y)
    (hC : 0 < C) (hu : a ^ 2 + b ^ 2 = 1)
    (hS : ∀ t x, HasDerivAt (fun s => S s x) (siteTorque w (3 * C * a) (S t) x) t)
    (hn : ∀ x, S 0 x ⬝ᵥ S 0 x = 1) (hside : ∀ x, 0 < b * S 0 x 2)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrb : 3 * r < b ^ 2) (hd : deficit w a (S 0) < C * (r ^ 2 / 4))
    (t : ℝ) (x : ι) :
    0 < b * S t x 2 ∧ transverseDistanceSq a (S t x) < r ^ 2 ∧ |S t x 2 - b| < 3 * r / |b| := by
  apply confinement_of_transverse_bound a b r (fun s => S s x) hu
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pi.mp (hS s x) 2).continuousAt)
    (fun s => (site_length w _ S hS s x).trans (hn x)) hr hr₁ hrb (hside x) _ t
  intro s
  have h := site_bound w C a hw hw₀ (S s) x
  rw [deficit_conserved w C a hw hs S hS] at h
  linarith only [lt_of_mul_lt_mul_left (h.trans_lt hd) hC.le]

end ColdAtoms.DipolarLatticeConfinement
