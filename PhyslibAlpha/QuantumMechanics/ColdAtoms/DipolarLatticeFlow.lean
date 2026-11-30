/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarLatticeConfinement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Global magnetization dynamics in a driven dipolar array

Every normalized spin configuration has a unique global resonant precession in rotating coordinates.

## i. Overview

The site torques are polynomial and preserve each local spin length. We multiply the vector
field by a smooth cutoff, solve the resulting globally bounded Lipschitz equation, and remove
the cutoff using the on-site conservation laws. All existence times range over the real line.

## ii. Key results

- `exists_unique_laboratory_flow` gives global existence and uniqueness for the actual rotating
  Zeeman field at arbitrary finite-array weights.
- `exists_confined_flow` propagates a small spatial perturbation of a tilted branch for all times.

## iii. Table of contents

- A. Bounded global evolution
- B. Removing the spin cutoff
- C. Laboratory-frame evolution

## iv. References

- J. M. Lee, *Introduction to Smooth Manifolds*, Chapter 9.
-/

public noncomputable section

namespace ColdAtoms.DipolarLatticeFlow

open DipolarTensor DipolarSpinor DipolarLockedSpin DipolarUniformSpinStability
open DipolarLatticeSpinModes DipolarLatticeConfinement Matrix Set Metric
open scoped Topology NNReal

/-! ## A. Bounded global evolution -/

/-- A time-dependent globally Lipschitz bounded field on each compact time interval
generates a trajectory on the entire real line. -/
lemma bounded_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (g : E) (hc : ∀ x, Continuous (fun t => F t x))
    (bounds : ∀ r : ℝ, ∃ K L : ℝ≥0, (∀ t ∈ Icc (-r) r, LipschitzWith K (F t)) ∧
      ∀ t ∈ Icc (-r) r, ∀ x, ‖F t x‖ ≤ L) :
    ∃ u : ℝ → E, u 0 = g ∧ ∀ t, HasDerivAt u (F t (u t)) t := by
  let R (t : ℝ) := |t| + 1
  have hR (t : ℝ) : 0 < R t := by dsimp [R]; positivity
  have hI (i : ℝ) : ∃ u : ℝ → E, u 0 = g ∧ ∀ t ∈ Ioo (-R i) (R i), HasDerivAt u (F t (u t)) t := by
    obtain ⟨K, L, hK, hL⟩ := bounds (R i)
    let t₀ : Icc (-R i) (R i) := ⟨0, by constructor <;> linarith [hR i]⟩
    have hpl : IsPicardLindelof F t₀ g (L * ⟨R i, (hR i).le⟩) 0 L K := by
      refine ⟨fun t ht => (hK t ht).lipschitzOnWith, fun x _ => (hc x).continuousOn,
        fun t ht x _ => hL t ht x, ?_⟩
      simp [t₀]
      exact le_rfl
    obtain ⟨u, hi, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u, hi, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hi hd using hI
  have agree (i j t : ℝ) (h₁ : t ∈ Ioo (-R i) (R i)) (h₂ : t ∈ Ioo (-R j) (R j)) :
      u i t = u j t := by
    let r := min (R i) (R j)
    have hr : 0 < r := lt_min (hR i) (hR j)
    have hsub {i' : ℝ} (hh : r ≤ R i') : Ioo (-r) r ⊆ Ioo (-R i') (R i') :=
      fun _ ht => ⟨(neg_le_neg hh).trans_lt ht.1, ht.2.trans_le hh⟩
    obtain ⟨K, _, hK, _⟩ := bounds r
    exact ODE_solution_unique_of_mem_Ioo (v := F) (s := fun _ => univ)
      (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
      (show 0 ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩)
      (fun t ht => ⟨hd i t (hsub (min_le_left ..) ht), mem_univ _⟩)
      (fun t ht => ⟨hd j t (hsub (min_le_right ..) ht), mem_univ _⟩)
      ((hi i).trans (hi j).symm) (show t ∈ Ioo (-r) r by
        rcases le_total (R i) (R j) with h | h
        · simpa [r, min_eq_left h] using h₁
        · simpa [r, min_eq_right h] using h₂)
  have ht (t : ℝ) : t ∈ Ioo (-R t) (R t) := abs_lt.mp (by dsimp [R]; linarith)
  refine ⟨fun t => u t t, hi 0, fun t => (hd t t (ht t)).congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds (ht t)) fun s hs => agree s t s (ht s) hs

/-! ## B. Removing the spin cutoff -/

variable {ι : Type*} [Fintype ι]

private lemma torque_smooth (w : ι → ι → ℝ) (p : ℝ) :
    ContDiff ℝ 1 (siteTorque w p) := by
  apply contDiff_pi.mpr
  intro x
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    simp [siteTorque, crossProduct, convolve, axialKernel, axial_apply, axial, Finset.sum_apply,
      vecHead, vecTail] <;> fun_prop

lemma unit_norm_le (S : ι → Cartesian) (hn : ∀ x, S x ⬝ᵥ S x = 1) : ‖S‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  have he := hn x
  simp only [dotProduct, ← sq] at he
  have hb := Finset.single_le_sum (f := fun j => S x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [he] using hb

private lemma scaled_length (w : ι → ι → ℝ) (p : ℝ) (k : ℝ → ℝ) (u : ℝ → ι → Cartesian)
    (hu : ∀ t, HasDerivAt u (k t • siteTorque w p (u t)) t) (x : ι) (t : ℝ) :
    u t x ⬝ᵥ u t x = u 0 x ⬝ᵥ u 0 x := by
  have hd (s : ℝ) : HasDerivAt (fun r => u r x ⬝ᵥ u r x) 0 s := by
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hu s) x)
    simp only [dotProduct, Fin.sum_univ_three, ← sq]
    convert (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2) using 1
    simp [siteTorque, crossProduct, vecHead, vecTail]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The resonant finite-array magnetization equation has exactly one trajectory through
every spin configuration with unit length at each site, for every real time. -/
lemma exists_unique_flow (w : ι → ι → ℝ) (p : ℝ) (S : ι → Cartesian) (hn : ∀ x, S x ⬝ᵥ S x = 1) :
    ∃! u : ℝ → ι → Cartesian, u 0 = S ∧ ∀ t, HasDerivAt u (siteTorque w p (u t)) t := by
  let χ : ContDiffBump (0 : ι → Cartesian) := ⟨1, 2, by norm_num, by norm_num⟩
  let F := fun m => χ m • siteTorque w p m
  have hc : HasCompactSupport F := χ.hasCompactSupport.smul_right
  have hs : ContDiff ℝ 1 F := χ.contDiff.smul (torque_smooth w p)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs one_ne_zero
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨u, hi, hd⟩ := bounded_global (fun _ => F) S (fun _ => continuous_const)
    (fun _ => ⟨K, ⟨max L 0, le_max_right ..⟩, fun _ _ => hK,
      fun _ _ x => (hL x).trans (le_max_left ..)⟩)
  have hcut {v : ℝ → ι → Cartesian} (hv : v 0 = S) {k : ℝ → ℝ}
      (h : ∀ t, HasDerivAt v (k t • siteTorque w p (v t)) t) (t : ℝ) : χ (v t) = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    exact unit_norm_le _ fun x => (scaled_length w p k v h x t).trans (hv ▸ hn x)
  have hu (t : ℝ) := hcut hi (k := fun s => χ (u s)) hd t
  refine ⟨u, ⟨hi, fun t => by simpa only [F, hu t, one_smul] using hd t⟩, ?_⟩
  rintro v ⟨hv, hdv⟩
  have hvcut (t : ℝ) := hcut hv (k := fun _ => 1) (fun s => by simpa using hdv s) t
  exact ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun s => ⟨by simpa only [F, hvcut s, one_smul] using hdv s,
      mem_univ _⟩) (fun s => ⟨hd s, mem_univ _⟩) (hv.trans hi.symm)

/-- A small initial energy deficit propagates as a bound for a globally existing spin
trajectory. All sites stay on the selected tilted branch for all positive and negative times. -/
lemma exists_confined_flow (w : ι → ι → ℝ) (C a b r : ℝ) (S : ι → Cartesian)
    (hw : ∀ x, ∑ y, w x y = C) (hs : ∀ x y, w x y = w y x) (hw₀ : ∀ x y, 0 ≤ w x y)
    (hC : 0 < C) (hu : a ^ 2 + b ^ 2 = 1) (hn : ∀ x, S x ⬝ᵥ S x = 1)
    (hside : ∀ x, 0 < b * S x 2) (hr : 0 < r) (hr₁ : r ≤ 1) (hrb : 3 * r < b ^ 2)
    (hd : deficit w a S < C * (r ^ 2 / 4)) :
    ∃ u : ℝ → ι → Cartesian, u 0 = S ∧ (∀ t, HasDerivAt u (siteTorque w (3 * C * a) (u t)) t) ∧
      ∀ t x, 0 < b * u t x 2 ∧ transverseDistanceSq a (u t x) < r ^ 2 ∧
        |u t x 2 - b| < 3 * r / |b| := by
  obtain ⟨u, ⟨hi, h⟩, _⟩ := exists_unique_flow w (3 * C * a) S hn
  exact ⟨u, hi, h, lattice_confinement w C a b r u hw hs hw₀ hC hu
    (fun t => hasDerivAt_pi.mp (h t)) (hi ▸ hn) (hi ▸ hside) hr hr₁ hrb (hi ▸ hd)⟩

/-! ## C. Laboratory-frame evolution -/

private lemma rotate_zero (m : Cartesian) : rotate 0 m = m := by
  funext i
  fin_cases i <;> simp [rotate]

private lemma rotate_cancel (φ : ℝ) (m : Cartesian) : rotate (-φ) (rotate φ m) = m := by
  have hs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  funext i
  fin_cases i <;> simp [rotate] <;> ring_nf <;> rw [hs] <;> ring

private lemma rotate_path {m : ℝ → Cartesian} {v : Cartesian} {t : ℝ} (h : HasDerivAt m v t)
    (ω : ℝ) : HasDerivAt (fun s => rotate (ω * s) (m s))
      (ω • crossProduct DipolarRotatingField.axis (rotate (ω * t) (m t)) + rotate (ω * t) v) t := by
  have hφ := (hasDerivAt_id t).const_mul ω
  have hd := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (hφ.cos.mul (hd 0)).sub (hφ.sin.mul (hd 1)) using 1
    · rfl
    · simp [rotate, crossProduct, DipolarRotatingField.axis]
      ring
  · convert (hφ.sin.mul (hd 0)).add (hφ.cos.mul (hd 1)) using 1
    · rfl
    · simp [rotate, crossProduct, DipolarRotatingField.axis]
      ring
  · simpa [rotate, crossProduct, DipolarRotatingField.axis] using hd 2

private lemma reverse_rate (ω φ : ℝ) (m v : Cartesian) :
    -ω • crossProduct DipolarRotatingField.axis (rotate (-φ) (rotate φ m)) +
      rotate (-φ) (ω • crossProduct DipolarRotatingField.axis (rotate φ m) + rotate φ v) = v := by
  rw [rotate_cancel]
  have hs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  funext i
  fin_cases i <;> simp [rotate, crossProduct, DipolarRotatingField.axis] <;>
    ring_nf <;> rw [hs] <;> ring

/-- The laboratory-frame precession, including the actual time-dependent Zeeman field,
has a unique global trajectory from any normalized initial lattice configuration at resonance. -/
lemma exists_unique_laboratory_flow (w : ι → ι → ℝ) (p ω : ℝ)
    (S : ι → Cartesian) (hn : ∀ x, S x ⬝ᵥ S x = 1) :
    ∃! u : ℝ → ι → Cartesian, u 0 = S ∧ IsSpinSolution w p ω ω u := by
  obtain ⟨u, ⟨hi, h⟩, uniq⟩ := exists_unique_flow w p S hn
  refine ⟨fun t x => rotate (ω * t) (u t x), ⟨by simp [hi, rotate_zero], ?_⟩, ?_⟩
  · intro t x
    rw [siteTorque_rotates]
    exact rotate_path (hasDerivAt_pi.mp (h t) x) ω
  · rintro v ⟨hv, hV⟩
    let U := fun t x => rotate (-(ω * t)) (v t x)
    have back (t : ℝ) (x : ι) : rotate (ω * t) (U t x) = v t x := by
      simpa [U] using rotate_cancel (-(ω * t)) (v t x)
    have hU (t : ℝ) : HasDerivAt U (siteTorque w p (U t)) t := by
      apply hasDerivAt_pi.mpr
      intro x
      have dh := rotate_path (hV t x) (-ω)
      have eqS : (fun y => rotate (ω * t) (U t y)) = v t := funext (back t)
      have ht := siteTorque_rotates w (U t) x p ω (ω * t)
      rw [eqS, back] at ht
      simp only [neg_mul, ht] at dh
      rw [← back t x, reverse_rate] at dh
      exact dh
    have he := uniq U ⟨by simp [U, hv, rotate_zero], hU⟩
    funext t x
    rw [← he, back]

end ColdAtoms.DipolarLatticeFlow
