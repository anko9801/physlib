/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarLockedSpin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Uniform-mode stability of a resonantly driven dipolar array

The rotating-frame torque has a growing equatorial mode and a conserved tilted-mode quadratic form.

## i. Overview

We linearize the interacting magnetization equation of the axial array on spatially uniform
tangent vectors. The uniform subspace is invariant because every site has the same signed
coupling row sum. We explicitly match the rotating-frame vector field to the laboratory torque.
The mode studied here has zero spatial wave number.

## ii. Key results

- `torque_in_rotating_frame` relates the reduced field to the full site convolution.
- `equatorial_growing_mode` gives an explicit exponential solution of the variational equation.
- `tilted_invariant` proves a positive quadratic invariant when the axial spin is nonzero.
- `tilted_nonlinear_confinement` bounds finite uniform perturbations on nonlinear trajectories.

## iii. Table of contents

- A. Uniform rotating frame
- B. Linearized modes
- C. Nonlinear confinement of uniform perturbations

## iv. References

- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://doi.org/10.1103/PhysRevA.101.043606
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarUniformSpinStability

open DipolarTensor DipolarSpinor DipolarRotatingField DipolarLockedSpin Matrix Real

/-! ## A. Uniform rotating frame -/

/-- Active rotation of a magnetization about the field axis. -/
def rotate (φ : ℝ) (m : Cartesian) : Cartesian :=
  ![cos φ * m 0 - sin φ * m 1, sin φ * m 0 + cos φ * m 1, m 2]

/-- Differentiate an axial rotation with arbitrary differentiable angle and input path. -/
lemma hasDerivAt_rotate {θ : ℝ → ℝ} {m : ℝ → Cartesian} {v : Cartesian} {ω t : ℝ}
    (hθ : HasDerivAt θ ω t) (h : HasDerivAt m v t) :
    HasDerivAt (fun s => rotate (θ s) (m s))
      (ω • crossProduct DipolarRotatingField.axis (rotate (θ t) (m t)) + rotate (θ t) v) t := by
  have hd := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (hθ.cos.mul (hd 0)).sub (hθ.sin.mul (hd 1)) using 1
    · rfl
    · simp [rotate, crossProduct, DipolarRotatingField.axis]
      ring
  · convert (hθ.sin.mul (hd 0)).add (hθ.cos.mul (hd 1)) using 1
    · rfl
    · simp [rotate, crossProduct, DipolarRotatingField.axis]
      ring
  · simpa [rotate, crossProduct, DipolarRotatingField.axis] using hd 2

/-- Resonant uniform-spin torque in rotating coordinates. The isotropic part of the dipolar
field is parallel to the spin and contributes zero torque. -/
def torque (C p : ℝ) (m : Cartesian) : Cartesian :=
  crossProduct ![p, 0, 3 * C * m 2] m

private lemma uniform_convolution {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (C : ℝ)
    (hw : ∀ x, ∑ y, w x y = C) (m : Cartesian) (x : ι) :
    convolve (axialKernel w) (fun _ => m) x = C • ![-m 0, -m 1, 2 * m 2] := by
  simp only [convolve, axialKernel, axial_apply, ← Finset.sum_smul, hw, axial]

/-- The kinematic part of the torque is the time derivative of the rotating axes. -/
lemma rotate_deriv (ω t : ℝ) (m : Cartesian) :
    HasDerivAt (fun s => rotate (ω * s) m) (ω • crossProduct axis (rotate (ω * t) m)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := (hasDerivAt_id t).const_mul ω
  fin_cases i
  · convert (h.cos.mul_const (m 0)).sub (h.sin.mul_const (m 1)) using 1
    · rfl
    · simp [axis, rotate, crossProduct]
      ring
  · convert (h.sin.mul_const (m 0)).add (h.cos.mul_const (m 1)) using 1
    · rfl
    · simp [axis, rotate, crossProduct]
      ring
  · convert hasDerivAt_const t (m 2) using 1
    · rfl
    · simp [axis, crossProduct]

/-- At resonance the laboratory torque splits exactly into frame rotation and transformed
internal torque, for every uniform magnetization, including nonstationary configurations. -/
lemma torque_in_rotating_frame {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (C : ℝ)
    (hw : ∀ x, ∑ y, w x y = C) (x : ι) (p ω φ : ℝ) (m : Cartesian) :
    crossProduct (orbit p ω φ + convolve (axialKernel w) (fun _ => rotate φ m) x) (rotate φ m) =
      ω • crossProduct axis (rotate φ m) + rotate φ (torque C p m) := by
  rw [uniform_convolution w C hw]
  have hs : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  funext i
  fin_cases i <;> simp [crossProduct, rotate, orbit, axis, torque] <;> ring_nf
  rw [hs]
  ring

/-! ## B. Linearized modes -/

/-- First variation of the actual torque at a spin vector in direction `v`. -/
def variation (C p : ℝ) (m v : Cartesian) : Cartesian :=
  crossProduct ![0, 0, 3 * C * v 2] m + crossProduct ![p, 0, 3 * C * m 2] v

private lemma torque_expand (C p ε : ℝ) (m v : Cartesian) :
    torque C p (m + ε • v) = torque C p m + ε • variation C p m v +
      ε ^ 2 • crossProduct ![0, 0, 3 * C * v 2] v := by
  funext i
  fin_cases i <;> simp [torque, variation, crossProduct] <;> ring

/-- Linearization is the directional derivative of the original rotating-frame vector field. -/
lemma variation_derivative (C p : ℝ) (m v : Cartesian) :
    HasDerivAt (fun ε : ℝ => torque C p (m + ε • v)) (variation C p m v) 0 := by
  simp_rw [torque_expand]
  apply hasDerivAt_pi.mpr
  intro i
  convert ((hasDerivAt_id (0 : ℝ)).mul_const ((variation C p m v) i) |>.const_add
    ((torque C p m) i)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
    (crossProduct ![0, 0, 3 * C * v 2] v i)) using 1
  · rfl
  · simp

/-- Coordinates of a tangent vector at the unit spin `(a,0,b)` in the meridional and
azimuthal directions respectively. -/
def tangent (a b ξ η : ℝ) : Cartesian := ![b * ξ, η, -a * ξ]

private lemma tangent_injective {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) {ξ η X Y : ℝ}
    (h : tangent a b ξ η = tangent a b X Y) : ξ = X ∧ η = Y := by
  have h₀ := congrFun h 0
  have h₂ := congrFun h 2
  change b * ξ = b * X at h₀
  change -a * ξ = -a * X at h₂
  exact ⟨by linear_combination b * h₀ - a * h₂ - (ξ - X) * hu, congrFun h 1⟩

/-- Linearized equatorial torque in the two tangent coordinates. -/
lemma equatorial_variation (C p ξ η : ℝ) :
    variation C p ![1, 0, 0] (tangent 1 0 ξ η) = tangent 1 0 (-p * η) ((p - 3 * C) * ξ) := by
  funext i
  fin_cases i <;> simp [variation, tangent, crossProduct]
  ring

/-- For a drive between zero and the positive dipolar threshold the equatorial tangent
equation has an exponentially growing mode with rate `sqrt (p (3 C - p))`. -/
lemma equatorial_growing_mode (C p : ℝ) (hp : 0 < p) (hC : p < 3 * C) :
    let γ := sqrt (p * (3 * C - p))
    0 < γ ∧ ∀ t : ℝ, HasDerivAt
      (fun s => tangent 1 0 (-p * exp (γ * s)) (γ * exp (γ * s)))
      (variation C p ![1, 0, 0] (tangent 1 0 (-p * exp (γ * t)) (γ * exp (γ * t)))) t := by
  intro γ
  have hg : γ ^ 2 = p * (3 * C - p) := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hC)), fun t => ?_⟩
  rw [equatorial_variation]
  have hd := ((hasDerivAt_id t).const_mul γ).exp
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [tangent] using hasDerivAt_const t (0 : ℝ)
  · convert hd.const_mul γ using 1
    · rfl
    · dsimp [tangent]
      linear_combination -exp (γ * t) * hg
  · convert hd.const_mul p using 1
    · funext s
      simp [tangent]
    · change -1 * (-p * (γ * exp (γ * t))) = p * (exp (γ * t) * (γ * 1))
      ring

/-- Tilted synchronous branches have a linearized oscillator in the tangent plane. -/
lemma tilted_variation (C a b ξ η : ℝ) :
    variation C (3 * C * a) ![a, 0, b] (tangent a b ξ η) =
      tangent a b (-3 * C * η) (3 * C * b ^ 2 * ξ) := by
  funext i
  fin_cases i <;> simp [variation, tangent, crossProduct] <;> ring_nf


/-- Every differentiable uniform tangent solution at a tilted branch preserves
`b² ξ² + η²`. For nonzero axial spin this controls both perturbation components. -/
lemma tilted_invariant (C a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (ξ η : ℝ → ℝ)
    (ξ' η' : ℝ → ℝ) (hξ : ∀ t, HasDerivAt ξ (ξ' t) t) (hη : ∀ t, HasDerivAt η (η' t) t)
    (h : ∀ t, tangent a b (ξ' t) (η' t) =
      variation C (3 * C * a) ![a, 0, b] (tangent a b (ξ t) (η t))) (l r : ℝ) :
    b ^ 2 * ξ l ^ 2 + η l ^ 2 = b ^ 2 * ξ r ^ 2 + η r ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s => b ^ 2 * ξ s ^ 2 + η s ^ 2) 0 t := by
    obtain ⟨hx, hy⟩ := tangent_injective hu ((h t).trans (tilted_variation C a b (ξ t) (η t)))
    convert (((hξ t).pow 2).const_mul (b ^ 2)).add ((hη t).pow 2) using 1
    rw [hx, hy]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) l r

/-! ## C. Nonlinear confinement of uniform perturbations -/

/-- Squared transverse distance to a synchronous spin in the rotating frame. -/
def transverseDistanceSq (a : ℝ) (m : Cartesian) := (m 0 - a) ^ 2 + m 1 ^ 2

private lemma conserved_norm (C p : ℝ) (m : ℝ → Cartesian)
    (hm : ∀ t, HasDerivAt m (torque C p (m t)) t) (t : ℝ) :
    (m t ⬝ᵥ m t) = (m 0 ⬝ᵥ m 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r => m r ⬝ᵥ m r) 0 s := by
    have h := hasDerivAt_pi.mp (hm s)
    simp only [dotProduct, Fin.sum_univ_three, ← sq]
    convert (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2) using 1
    simp [torque, crossProduct]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The transverse radius about a tilted synchronous spin is conserved by the full
uniform nonlinear equation, including finite perturbations. -/
lemma transverse_conserved (C a : ℝ) (m : ℝ → Cartesian)
    (hm : ∀ t, HasDerivAt m (torque C (3 * C * a) (m t)) t) (t : ℝ) :
    transverseDistanceSq a (m t) = transverseDistanceSq a (m 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r => transverseDistanceSq a (m r)) 0 s := by
    have h := hasDerivAt_pi.mp (hm s)
    convert ((((h 0).sub_const a).pow 2).add ((h 1).pow 2)) using 1
    · rfl
    · simp [torque, crossProduct]
      ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

private lemma axial_square_bound (a b r : ℝ) (m : Cartesian) (hu : a ^ 2 + b ^ 2 = 1)
    (hm : m ⬝ᵥ m = 1) (hr : 0 < r) (hr₁ : r ≤ 1) (hd : transverseDistanceSq a m < r ^ 2) :
    |m 2 ^ 2 - b ^ 2| < 3 * r := by
  have hx : |m 0 - a| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    simpa only [sq_abs] using
      (show (m 0 - a) ^ 2 < r ^ 2 by unfold transverseDistanceSq at hd; nlinarith [sq_nonneg (m 1)])
  have ha : |a| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith [sq_nonneg b]
  have he : m 2 ^ 2 - b ^ 2 = -(transverseDistanceSq a m + 2 * (a * (m 0 - a))) := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at hm
    unfold transverseDistanceSq
    linear_combination hm - hu
  rw [he, abs_neg]
  apply (abs_add_le _ _).trans_lt
  rw [abs_of_nonneg (show 0 ≤ transverseDistanceSq a m by unfold transverseDistanceSq; positivity),
    abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hp := mul_le_mul_of_nonneg_right ha (abs_nonneg (m 0 - a))
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]

/-- Geometric confinement on the unit sphere from control of the transverse coordinates
and continuity of the axial coordinate. -/
lemma confinement_of_transverse_bound (a b r : ℝ) (m : ℝ → Cartesian) (hu : a ^ 2 + b ^ 2 = 1)
    (hcZ : Continuous (fun s => m s 2)) (hn : ∀ s, m s ⬝ᵥ m s = 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrb : 3 * r < b ^ 2) (hside : 0 < b * m 0 2)
    (hd : ∀ s, transverseDistanceSq a (m s) < r ^ 2) (t : ℝ) :
    0 < b * m t 2 ∧ transverseDistanceSq a (m t) < r ^ 2 ∧ |m t 2 - b| < 3 * r / |b| := by
  have hs (s : ℝ) := axial_square_bound a b r (m s) hu (hn s)
    hr hr₁ (hd s)
  have hb : b ≠ 0 := by rintro rfl; simp at hside
  have hpos : 0 < b * m t 2 := by
    by_contra! h
    have hc : Continuous (fun s => b * m s 2) := continuous_const.mul hcZ
    obtain ⟨s, hz⟩ := intermediate_value_univ t 0 hc (show _ ∈ Set.Icc _ _ from ⟨h, hside.le⟩)
    have hzero := (mul_eq_zero.mp hz).resolve_left hb
    have hh := hs s
    rw [hzero, zero_pow (by decide), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg b)] at hh
    linarith
  refine ⟨hpos, hd t, (lt_div_iff₀ (abs_pos.mpr hb)).mpr ?_⟩
  have hsum : |b| ≤ |m t 2 + b| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simp only [sq_abs]
    nlinarith [sq_nonneg (m t 2)]
  have hprod := mul_le_mul_of_nonneg_left hsum (abs_nonneg (m t 2 - b))
  rw [← abs_mul (m t 2 - b) (m t 2 + b),
    show (m t 2 - b) * (m t 2 + b) = m t 2 ^ 2 - b ^ 2 by ring] at hprod
  exact hprod.trans_lt (hs t)

/-- A sufficiently small, finite uniform perturbation stays on its initial tilted branch.
At every time its transverse distance is less than `r` and its axial error is less than
`3r/|b|`. The estimate applies on entire trajectories of the nonlinear precession equation. -/
lemma tilted_nonlinear_confinement (C a b r : ℝ) (m : ℝ → Cartesian) (hu : a ^ 2 + b ^ 2 = 1)
    (hm : ∀ t, HasDerivAt m (torque C (3 * C * a) (m t)) t) (hn : m 0 ⬝ᵥ m 0 = 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrb : 3 * r < b ^ 2) (hside : 0 < b * m 0 2)
    (hclose : transverseDistanceSq a (m 0) < r ^ 2) (t : ℝ) :
    0 < b * m t 2 ∧ transverseDistanceSq a (m t) < r ^ 2 ∧ |m t 2 - b| < 3 * r / |b| := by
  have hd (s : ℝ) := (transverse_conserved C a m hm s).trans_lt hclose
  exact confinement_of_transverse_bound a b r m hu
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pi.mp (hm s) 2).continuousAt)
    (fun s => (conserved_norm _ _ m hm s).trans hn) hr hr₁ hrb hside hd t

end ColdAtoms.DipolarUniformSpinStability
