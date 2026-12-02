/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

/-!
# Averages of coherent amplitudes

Random phases and exponential intensities give the moments `E[zᵃ z̄ᵇ] = δ_{ab} Π a_j!`.

## i. Overview

A random vector `z ∈ ℂ^ι` is built from independent coordinates `z_j = √(r_j) ζ^{ω_j}`. The
intensity `r_j` is exponentially distributed and the phase `ω_j` is uniform on the `L`-th roots
of unity `ζ = e^{2πi/L}`. Averaging a monomial `Π_j z_j^{a_j} z̄_j^{b_j}` factorizes over the
coordinates. The phase average of `ζ^{ω(a-b)}` vanishes unless `a = b`, as long as both
exponents are below `L`, and the intensity average of `r^a` is the Euler integral `a!`. Hence

`E[Π_j z_j^{a_j} z̄_j^{b_j}] = δ_{ab} Π_j a_j!`.

These are the moments of the complex Gaussian distribution, up to the degree `L - 1`. With
finitely many phases they come from a finite sum and a product of one-dimensional Euler
integrals, which is all that the coherent-state resolution of the identity on a sector of the
Fock space uses.

## ii. Key results

- `CoherentAverage.sum_phase` is the orthogonality of the discrete phases.
- `CoherentAverage.integral_intensity` is the Euler integral `∫ e^{-r} r^a = a!`.
- `CoherentAverage.average_monomial` gives the moments of the random vector.

## iii. Table of contents

- A. Phases and intensities
- B. The average and its moments

## iv. References

- R. J. Glauber, *Coherent and incoherent states of the radiation field*, Phys. Rev. 131,
  2766–2788 (1963), https://doi.org/10.1103/PhysRev.131.2766.
-/

@[expose] public noncomputable section

namespace ColdAtoms.CoherentAverage

open Finset MeasureTheory Complex Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-!
## A. Phases and intensities
-/

/-- The primitive root of unity `ζ = e^{2πi/L}`. -/
def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / L)

lemma isPrimitiveRoot_root (hL : L ≠ 0) : IsPrimitiveRoot (root L) L :=
  Complex.isPrimitiveRoot_exp L hL

lemma norm_root_pow (hL : L ≠ 0) (m : ℕ) : ‖root L ^ m‖ = 1 := by
  rw [norm_pow, (isPrimitiveRoot_root hL).norm'_eq_one hL, one_pow]

lemma star_root_pow (hL : L ≠ 0) (m : ℕ) : star (root L ^ m) = (root L ^ m)⁻¹ := by
  have h := norm_root_pow hL m
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

/-- **Orthogonality of the phases.** For exponents below `L`, the average of
`ζ^{ω a} ζ̄^{ω b}` over the `L` phases is `δ_{ab}`. -/
lemma sum_phase {a b : ℕ} (ha : a < L) (hb : b < L) :
    ∑ ω : Fin L, (root L ^ (ω : ℕ)) ^ a * star (root L ^ (ω : ℕ)) ^ b =
      if a = b then (L : ℂ) else 0 := by
  have hL : L ≠ 0 := by omega
  have hζ := isPrimitiveRoot_root hL
  have hne : root L ≠ 0 := hζ.ne_zero hL
  set y := root L ^ a * (root L ^ b)⁻¹
  have hterm : ∀ ω : Fin L, (root L ^ (ω : ℕ)) ^ a * star (root L ^ (ω : ℕ)) ^ b =
      y ^ (ω : ℕ) := fun ω => by
    rw [star_root_pow hL, inv_pow, ← pow_mul, ← pow_mul, mul_pow, inv_pow, ← pow_mul,
      ← pow_mul, mul_comm a, mul_comm b]
  rw [sum_congr rfl fun ω _ => hterm ω, Fin.sum_univ_eq_sum_range (fun i => y ^ i) L]
  split_ifs with hab
  · subst hab
    simp [y, hne]
  · have hy : y ≠ 1 := by
      intro h
      apply hab
      apply hζ.pow_inj ha hb
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hne)] at h
      exact h
    have hyL : y ^ L = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hy, hyL, sub_self, zero_div]

/-- **The Euler integral.** `∫_0^∞ e^{-r} r^a dr = a!`. -/
lemma integral_intensity (a : ℕ) :
    ∫ r in Ioi (0 : ℝ), (Real.exp (-r) : ℂ) * (Real.sqrt r : ℂ) ^ (2 * a) = (a.factorial : ℂ) := by
  have h : ∫ r in Ioi (0 : ℝ), (Real.exp (-r) : ℂ) * (Real.sqrt r : ℂ) ^ (2 * a) =
      ((∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ ((a + 1 : ℝ) - 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (0 : ℝ) ≤ r := le_of_lt hr
    simp only [add_sub_cancel_right, Real.rpow_natCast]
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hr']
    push_cast
    ring
  rw [h, ← Real.Gamma_eq_integral (by positivity), show (a + 1 : ℝ) = ((a : ℕ) : ℝ) + 1 by rfl,
    Real.Gamma_nat_eq_factorial]
  push_cast
  rfl

/-!
## B. The average and its moments
-/

/-- The random vector `z_j = √(r_j) ζ^{ω_j}`. -/
def coherent (L : ℕ) (ω : ι → Fin L) (r : ι → ℝ) : ι → ℂ :=
  fun j => (Real.sqrt (r j) : ℂ) * root L ^ (ω j : ℕ)

/-- The average over uniform phases `ω_j` and exponential intensities `r_j`. -/
def average (L : ℕ) (F : (ι → Fin L) → (ι → ℝ) → ℂ) : ℂ :=
  ((L : ℂ) ^ Fintype.card ι)⁻¹ * ∑ ω, ∫ r, (∏ j, (Real.exp (-r j) : ℂ)) * F ω r
    ∂(Measure.pi fun _ => volume.restrict (Ioi 0))

/-- The average of one coordinate's monomial. -/
lemma sum_integral_coordinate {a b : ℕ} (ha : a < L) (hb : b < L) :
    ∑ ω : Fin L, ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) *
        (((Real.sqrt t : ℂ) * root L ^ (ω : ℕ)) ^ a *
          star ((Real.sqrt t : ℂ) * root L ^ (ω : ℕ)) ^ b) =
      if a = b then (L : ℂ) * (a.factorial : ℂ) else 0 := by
  have hfac : ∀ ω : Fin L, ∀ t : ℝ, (Real.exp (-t) : ℂ) *
      (((Real.sqrt t : ℂ) * root L ^ (ω : ℕ)) ^ a *
        star ((Real.sqrt t : ℂ) * root L ^ (ω : ℕ)) ^ b) =
      ((Real.exp (-t) : ℂ) * (Real.sqrt t : ℂ) ^ (a + b)) *
        ((root L ^ (ω : ℕ)) ^ a * star (root L ^ (ω : ℕ)) ^ b) := fun ω t => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [hfac, integral_mul_const]
  rw [← mul_sum, sum_phase ha hb]
  split_ifs with hab
  · subst hab
    rw [← two_mul, integral_intensity]
    ring
  · rw [mul_zero]

/-- **The moments of the random vector.** For exponents below `L`,
`E[Π_j z_j^{a_j} z̄_j^{b_j}] = δ_{ab} Π_j a_j!`. -/
theorem average_monomial (hL0 : L ≠ 0) (a b : ι → ℕ) (ha : ∀ j, a j < L) (hb : ∀ j, b j < L) :
    average L (fun ω r => ∏ j, coherent L ω r j ^ a j * star (coherent L ω r j) ^ b j) =
      if a = b then ∏ j, ((a j).factorial : ℂ) else 0 := by
  have hpt : ∀ ω : ι → Fin L, ∀ r : ι → ℝ,
      (∏ j, (Real.exp (-r j) : ℂ)) * ∏ j, coherent L ω r j ^ a j * star (coherent L ω r j) ^ b j =
        ∏ j, ((Real.exp (-r j) : ℂ) * (((Real.sqrt (r j) : ℂ) * root L ^ (ω j : ℕ)) ^ a j *
          star ((Real.sqrt (r j) : ℂ) * root L ^ (ω j : ℕ)) ^ b j)) := fun ω r => by
    rw [← prod_mul_distrib]
    rfl
  unfold average
  simp only [hpt]
  rw [sum_congr rfl fun ω _ => integral_fintype_prod_eq_prod (fun j t =>
    (Real.exp (-t) : ℂ) * (((Real.sqrt t : ℂ) * root L ^ (ω j : ℕ)) ^ a j *
      star ((Real.sqrt t : ℂ) * root L ^ (ω j : ℕ)) ^ b j))]
  rw [← Fintype.prod_sum (fun j (w : Fin L) => ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) *
      (((Real.sqrt t : ℂ) * root L ^ (w : ℕ)) ^ a j *
        star ((Real.sqrt t : ℂ) * root L ^ (w : ℕ)) ^ b j))]
  simp only [sum_integral_coordinate (ha _) (hb _)]
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast hL0
  split_ifs with hab
  · subst hab
    simp only [ite_true, prod_mul_distrib, prod_const, card_univ]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL), one_mul]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]

end ColdAtoms.CoherentAverage
