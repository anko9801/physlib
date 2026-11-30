/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarUniformSpinStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spatial spin modes of a resonantly driven axial array

The bond-matrix eigenvalues determine the tangent dynamics of inhomogeneous magnetic modes.

## i. Overview

Each site carries a unit spin coupled to the other sites by the axial dipolar tensor.
The rotating frame removes the resonant Zeeman precession. We differentiate the site
equation along a spatial eigenprofile of the signed interaction weights. This retains
the site dependence of the dipolar field. Nonnegative weights give positive oscillator
coefficients for every real eigenmode about either tilted branch.

## ii. Key results

- `equatorial_mode` and `tilted_mode` differentiate the full site torques.
- `tilted_mode_stability` gives a positive conserved energy for each spatial eigenmode.

## iii. Table of contents

- A. Site torques and spatial eigenprofiles
- B. Linearization and mode stability

## iv. References

- S. Yi and H. Pu, *Spontaneous spin textures in dipolar spinor condensates*.
  https://arxiv.org/abs/cond-mat/0606099
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarLatticeSpinModes

open DipolarTensor DipolarSpinor DipolarRotatingField DipolarLockedSpin DipolarUniformSpinStability
open Matrix

variable {ι : Type*} [Fintype ι]

/-! ## A. Site torques and spatial eigenprofiles -/


/-- Site torque with the resonant longitudinal field removed by frame rotation. -/
def siteTorque (w : ι → ι → ℝ) (p : ℝ) (S : ι → Cartesian) (x : ι) : Cartesian :=
  crossProduct (![p, 0, 0] + convolve (axialKernel w) S x) (S x)

/-- A real spatial profile of the dipolar weight matrix with eigenvalue `D`. -/
def Eigenprofile (w : ι → ι → ℝ) (D : ℝ) (f : ι → ℝ) : Prop :=
  ∀ x, ∑ y, w x y * f y = D * f x

private lemma axial_rotate (φ : ℝ) (m : Cartesian) : axial (rotate φ m) = rotate φ (axial m) := by
  funext i
  fin_cases i <;> simp [rotate, axial] <;> ring

private lemma convolve_rotate (w : ι → ι → ℝ) (φ : ℝ) (S : ι → Cartesian) (x : ι) :
    convolve (axialKernel w) (fun y => rotate φ (S y)) x =
      rotate φ (convolve (axialKernel w) S x) := by
  simp only [convolve, axialKernel, axial_apply, axial_rotate]
  funext i
  fin_cases i <;> simp [rotate, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_sub, mul_add, mul_left_comm]

/-- The site equation in rotating coordinates agrees with the laboratory-frame equation for
arbitrary spatial profiles. The kinematic term is evaluated by `rotate_deriv`. -/
lemma siteTorque_rotates (w : ι → ι → ℝ) (S : ι → Cartesian) (x : ι) (p ω φ : ℝ) :
    crossProduct (orbit p ω φ + convolve (axialKernel w) (fun y => rotate φ (S y)) x)
      (rotate φ (S x)) =
        ω • crossProduct axis (rotate φ (S x)) + rotate φ (siteTorque w p S x) := by
  rw [convolve_rotate]
  have hs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  funext i
  fin_cases i <;> simp [crossProduct, rotate, orbit, axis, siteTorque, vecHead, vecTail] <;> ring_nf
  rw [hs]
  ring

private lemma field_mode (w : ι → ι → ℝ) (C : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    {D : ℝ} {f : ι → ℝ} (hf : Eigenprofile w D f) (m v : Cartesian) (x : ι) (ε : ℝ) :
    convolve (axialKernel w) (fun y => m + ε • (f y • v)) x =
      C • axial m + ε • ((D * f x) • axial v) := by
  simp only [convolve, axialKernel, mulVec_add, mulVec_smul, axial_apply, Finset.sum_add_distrib,
    ← Finset.sum_smul, hw]
  simp only [smul_smul, ← Finset.sum_smul, ← Finset.mul_sum, mul_comm (f _) (w x _), hf x]

/-! ## B. Linearization and mode stability -/

private lemma cross_line (A B m v : Cartesian) :
    HasDerivAt (fun ε : ℝ => crossProduct (A + ε • B) (m + ε • v))
      (crossProduct B m + crossProduct A v) 0 := by
  have hd (q r : Cartesian) (i : Fin 3) :
      HasDerivAt (fun ε : ℝ => (q + ε • r) i) (r i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r i)).const_add (q i)
  apply hasDerivAt_pi.mpr
  intro i
  have h (j k : Fin 3) := ((hd A B j).mul (hd m v k)).sub ((hd A B k).mul (hd m v j))
  fin_cases i
  · convert h 1 2 using 1
    · rfl
    · simp [crossProduct]
      ring
  · convert h 2 0 using 1
    · rfl
    · simp [crossProduct]
      ring
  · convert h 0 1 using 1
    · rfl
    · simp [crossProduct]
      ring

private lemma mode_derivative (w : ι → ι → ℝ) (C p : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    {D : ℝ} {f : ι → ℝ} (hf : Eigenprofile w D f) (m v : Cartesian) (x : ι) :
    HasDerivAt (fun ε : ℝ => siteTorque w p (fun y => m + ε • (f y • v)) x)
      (f x • (crossProduct (D • axial v) m + crossProduct (![p, 0, 0] + C • axial m) v)) 0 := by
  simp only [siteTorque, field_mode w C hw hf, ← add_assoc]
  convert cross_line (![p, 0, 0] + C • axial m) ((D * f x) • axial v) m (f x • v) using 1
  funext i
  fin_cases i <;> simp [crossProduct] <;> ring

/-- Site-dependent linearization at the equatorial branch. The squared growth rate
is `−(p−C+D)(p−C−2D)`. The constant profile has `D=C`. -/
lemma equatorial_mode (w : ι → ι → ℝ) (C p : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    {D : ℝ} {f : ι → ℝ} (hf : Eigenprofile w D f) (ξ η : ℝ) (x : ι) :
    HasDerivAt (fun ε : ℝ => siteTorque w p (fun y => ![1, 0, 0] + ε • (f y • tangent 1 0 ξ η)) x)
      (f x • tangent 1 0 (-(p - C + D) * η) ((p - C - 2 * D) * ξ)) 0 := by
  convert mode_derivative w C p hw hf ![1, 0, 0] (tangent 1 0 ξ η) x using 1
  apply congrArg (fun v : Cartesian => f x • v)
  funext i
  fin_cases i <;> simp [crossProduct, tangent, axial] <;> ring

/-- Site-dependent linearization at a tilted synchronous branch. -/
lemma tilted_mode (w : ι → ι → ℝ) (C a b : ℝ) (hw : ∀ x, ∑ y, w x y = C)
    (hu : a ^ 2 + b ^ 2 = 1) {D : ℝ} {f : ι → ℝ} (hf : Eigenprofile w D f) (ξ η : ℝ) (x : ι) :
    HasDerivAt (fun ε : ℝ => siteTorque w (3 * C * a)
      (fun y => ![a, 0, b] + ε • (f y • tangent a b ξ η)) x)
      (f x • tangent a b (-(2 * C + D) * η) ((2 * C + D - 3 * D * a ^ 2) * ξ)) 0 := by
  convert mode_derivative w C _ hw hf ![a, 0, b] (tangent a b ξ η) x using 1
  apply congrArg (fun v : Cartesian => f x • v)
  funext i
  fin_cases i <;> simp [crossProduct, tangent, axial] <;> ring_nf
  linear_combination -(2 * C + D) * ξ * hu

private lemma eigenvalue_bound (w : ι → ι → ℝ) {C D : ℝ} (hw : ∀ x, ∑ y, w x y = C)
    (hw₀ : ∀ x y, 0 ≤ w x y) {f : ι → ℝ} (hf : Eigenprofile w D f) (hn : ∃ x, f x ≠ 0) :
    |D| ≤ C := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|) ⟨z, Finset.mem_univ _⟩
  have hpos := (abs_pos.mpr hz).trans_le (hx z (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hpos
  calc
    |D| * |f x| = |∑ y, w x y * f y| := by rw [hf x, abs_mul]
    _ ≤ ∑ y, |w x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, w x y * |f x| := Finset.sum_le_sum fun y _ => by
      rw [abs_mul, abs_of_nonneg (hw₀ x y)]
      exact mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ _)) (hw₀ x y)
    _ = C * |f x| := by rw [← Finset.sum_mul, hw]

/-- Every nonzero real mode of a nonnegative axial coupling matrix at a tilted branch has a
positive conserved oscillator energy. No translation invariance of the weights is needed. -/
lemma tilted_mode_stability (w : ι → ι → ℝ) {C D a b : ℝ} (hw : ∀ x, ∑ y, w x y = C)
    (hw₀ : ∀ x y, 0 ≤ w x y) (hC : 0 < C) (hu : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0)
    {f : ι → ℝ} (hf : Eigenprofile w D f) (hn : ∃ x, f x ≠ 0)
    (ξ η : ℝ → ℝ) (hξ : ∀ t, HasDerivAt ξ (-(2 * C + D) * η t) t)
    (hη : ∀ t, HasDerivAt η ((2 * C + D - 3 * D * a ^ 2) * ξ t) t) :
    let A := 2 * C + D
    let B := 2 * C + D - 3 * D * a ^ 2
    0 < A ∧ 0 < B ∧ ∀ l r, B * ξ l ^ 2 + A * η l ^ 2 = B * ξ r ^ 2 + A * η r ^ 2 := by
  intro A B
  obtain ⟨hlo, hhi⟩ := abs_le.mp (eigenvalue_bound w hw hw₀ hf hn)
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by
    dsimp [B]
    rcases le_or_gt D 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD (sq_nonneg a)]
    · nlinarith [mul_pos hD (sq_pos_of_ne_zero hb),
        show D * (a ^ 2 + b ^ 2) = D by rw [hu, mul_one]]
  refine ⟨hA, hB, fun l r => ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun s => B * ξ s ^ 2 + A * η s ^ 2) 0 t := by
    convert (((hξ t).pow 2).const_mul B).add (((hη t).pow 2).const_mul A) using 1
    dsimp [A, B]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) l r

end ColdAtoms.DipolarLatticeSpinModes
