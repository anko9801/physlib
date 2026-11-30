/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness for bounded collision hierarchies

Repeated time integration controls the propagation of information from higher marginals.

## i. Overview

Level `k` denotes the `k+1`-particle marginal in an interaction picture. A bounded
collision map from level `k+1` to level `k` may depend on time and has norm at most
`C(k+1)`. The space of each marginal can be a different Banach space.
The marginals satisfy the integral (Duhamel) evolution equation and have exponential
growth at most `M R^k` in the level. Integrating `j` times gives a binomial factor.
For fixed `k` this factor grows polynomially with `j`. Thus information from arbitrarily
high levels vanishes on a short time interval. Restarting the equation proves uniqueness
on any finite interval. A continuum contact interaction requires a bound on the chosen
marginal spaces before this theorem applies.

## ii. Key results

- `iterated_bound` gives an explicit bound after any number of collision steps.
- `eq_zero_local` proves uniqueness over a time increment with `C R (t-a) < 1`.
- `unique_on` compares two solutions on the entire time interval.

## iii. Table of contents

- A. Mild solutions and collision rates
- B. Iterated collision estimates
- C. Uniqueness on a finite interval

## iv. References

- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*,
  Rev. Mod. Phys. 52, 569 (1980). https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoundedHierarchy

open MeasureTheory Set Filter
open scoped Topology

universe u

variable {X : ℕ → Type u} [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
variable {B : ∀ k : ℕ, ℝ → X (k + 1) →L[ℝ] X k} {T : ℝ} {u v : ∀ k : ℕ, ℝ → X k}

/-! ## A. Mild solutions and collision rates -/

/-- Marginals solving the hierarchy in integral form, with time-dependent coupling maps. -/
structure IsSolutionOn (B : ∀ k : ℕ, ℝ → X (k + 1) →L[ℝ] X k)
    (u : ∀ k : ℕ, ℝ → X k) (T : ℝ) : Prop where
  /-- Each collision term is Bochner integrable in time. -/
  integrable (k : ℕ) : IntervalIntegrable (fun s => B k s (u (k + 1) s)) volume 0 T
  /-- The interaction-picture Duhamel equation from the initial time. -/
  duhamel (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u k t = u k 0 + ∫ s in 0..t, B k s (u (k + 1) s)

lemma IsSolutionOn.integrable_between (hu : IsSolutionOn B u T) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun s => B k s (u (k + 1) s)) volume a b := by
  apply (hu.integrable k).mono_set
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

/-- The same evolution law holds when restarted at an intermediate time. -/
lemma IsSolutionOn.restart (hu : IsSolutionOn B u T) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    u k b = u k a + ∫ s in a..b, B k s (u (k + 1) s) := by
  rw [hu.duhamel k ⟨ha.trans hab, hb⟩, hu.duhamel k ⟨ha, hab.trans hb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (hu.integrable_between k le_rfl ha (hab.trans hb)) (hu.integrable_between k ha hab hb)]

lemma IsSolutionOn.sub (hu : IsSolutionOn B u T) (hv : IsSolutionOn B v T) :
    IsSolutionOn B (fun k s => u k s - v k s) T where
  integrable k := by simpa only [map_sub] using (hu.integrable k).sub (hv.integrable k)
  duhamel k t ht := by
    rw [hu.duhamel k ht, hv.duhamel k ht]
    simp_rw [map_sub, intervalIntegral.integral_sub (hu.integrable_between k le_rfl ht.1 ht.2)
      (hv.integrable_between k le_rfl ht.1 ht.2)]
    abel

/-- Summing one uniformly bounded collision for each retained particle gives linear growth. -/
lemma norm_sum_collisions_le (k : ℕ) {C : ℝ} (A : Fin (k + 1) → X (k + 1) →L[ℝ] X k)
    (hA : ∀ i, ‖A i‖ ≤ C) : ‖∑ i, A i‖ ≤ C * ((k : ℝ) + 1) := by
  calc
    _ ≤ ∑ i, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (k + 1), C := Finset.sum_le_sum fun i _ => hA i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-! ## B. Iterated collision estimates -/

private lemma choose_step (k j : ℕ) :
    (((k + 1 + j).choose j : ℕ) : ℝ) * (k + 1 : ℝ) =
      (((k + (j + 1)).choose (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) := by
  have h := Nat.choose_mul (n := k + (j + 1)) (k := j + 1) (s := j) (Nat.le_succ j)
  rw [Nat.choose_succ_self_right, show k + (j + 1) - j = k + 1 by omega,
    show j + 1 - j = 1 by omega, Nat.choose_one_right] at h
  exact_mod_cast (by simpa only [Nat.add_right_comm k 1 j, Nat.add_assoc] using h.symm :
    (k + 1 + j).choose j * (k + 1) = (k + (j + 1)).choose (j + 1) * (j + 1))

private lemma integral_shift_pow (a t : ℝ) (j : ℕ) :
    ∫ s in a..t, (s - a) ^ j = (t - a) ^ (j + 1) / (j + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => s ^ j), sub_self, integral_pow]
  simp

/-- The bound on information propagated from a level `j` collisions higher. -/
def collisionTail (C M R : ℝ) (k j : ℕ) (t : ℝ) : ℝ :=
  M * R ^ k * (k + j).choose j * (C * R * t) ^ j

/-- Integrating the next-level tail gives the tail for one more collision. -/
lemma integral_collisionTail (C M R a t : ℝ) (k j : ℕ) :
    ∫ s in a..t, (C * (k + 1 : ℝ) * collisionTail C M R (k + 1) j (s - a)) =
      collisionTail C M R k (j + 1) (t - a) := by
  let D : ℝ := C * (k + 1 : ℝ) * (M * R ^ (k + 1)) * (k + 1 + j).choose j * (C * R) ^ j
  have h (s : ℝ) : C * (k + 1 : ℝ) * collisionTail C M R (k + 1) j (s - a) =
      D * (s - a) ^ j := by unfold D collisionTail; rw [mul_pow (C * R)]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_shift_pow]
  unfold D collisionTail
  rw [pow_succ R, pow_succ (C * R * (t - a)), pow_succ (t - a), mul_pow (C * R)]
  field_simp
  linear_combination M * R ^ k * R * C * (C * R) ^ j * (t - a) ^ j * (t - a) * choose_step k j

/-- After `j` integrations the influence of the higher marginals is bounded by a binomial
coefficient times a power of elapsed time. Only the first `j` lower levels need vanish at `a`. -/
lemma iterated_bound (hu : IsSolutionOn B u T) {C M R : ℝ} (hC : 0 ≤ C)
    (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsize : ∀ k t, t ∈ Icc 0 T → ‖u k t‖ ≤ M * R ^ k) {a : ℝ} (ha : 0 ≤ a) (j k : ℕ)
    {t : ℝ} (hat : a ≤ t) (ht : t ≤ T) (hzero : ∀ i, k ≤ i → i < k + j → u i a = 0) :
    ‖u k t‖ ≤ M * R ^ k * (k + j).choose j * (C * R * (t - a)) ^ j := by
  induction j generalizing k t with
  | zero => simpa using hsize k t ⟨ha.trans hat, ht⟩
  | succ j ih =>
    have hpoint (s : ℝ) (hs : s ∈ Icc a t) :
        ‖B k s (u (k + 1) s)‖ ≤ C * (k + 1 : ℝ) * collisionTail C M R (k + 1) j (s - a) := by
      have hi := ih (k + 1) hs.1 (hs.2.trans ht) (fun i hi hj => hzero i (by omega) (by omega))
      calc
        _ ≤ ‖B k s‖ * ‖u (k + 1) s‖ := (B k s).le_opNorm _
        _ ≤ (C * (k + 1 : ℝ)) *
            (M * R ^ (k + 1) * (k + 1 + j).choose j * (C * R * (s - a)) ^ j) :=
          mul_le_mul (hB k s ⟨ha.trans hs.1, hs.2.trans ht⟩) hi (norm_nonneg _) (by positivity)
        _ = _ := rfl
    rw [hu.restart k ha hat ht, hzero k le_rfl (by omega), zero_add]
    calc
      _ ≤ ∫ s in a..t, ‖B k s (u (k + 1) s)‖ := intervalIntegral.norm_integral_le_integral_norm hat
      _ ≤ ∫ s in a..t, C * (k + 1 : ℝ) * collisionTail C M R (k + 1) j (s - a) :=
        intervalIntegral.integral_mono_on hat
        (hu.integrable_between k ha hat ht).norm
        ((show Continuous (fun s : ℝ => C * (k + 1 : ℝ) *
          collisionTail C M R (k + 1) j (s - a)) by
            unfold collisionTail
            fun_prop).intervalIntegrable
            _ _) hpoint
      _ = _ := integral_collisionTail C M R a t k j

/-! ## C. Uniqueness on a finite interval -/

/-- On a short interval the effect of an arbitrarily distant level tends to zero. -/
lemma collisionTail_tendsto_zero {C M R t : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hq : 0 ≤ C * R * t) (hshort : C * R * t < 1) (k : ℕ) :
    Tendsto (fun j => collisionTail C M R k j t) atTop (𝓝 0) := by
  let q := C * R * t
  have hb : ∀ᶠ j : ℕ in atTop,
      collisionTail C M R k j t ≤ (M * R ^ k * 2 ^ k) * ((j : ℝ) ^ k * q ^ j) := by
    filter_upwards [eventually_ge_atTop k] with j hj
    have hc : (k + j).choose j ≤ (2 * j) ^ k := by
      rw [← Nat.choose_symm_add (a := k) (b := j)]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have hc' : (((k + j).choose j : ℕ) : ℝ) ≤ (2 * (j : ℝ)) ^ k := by exact_mod_cast hc
    calc
      _ = M * R ^ k * (k + j).choose j * q ^ j := rfl
      _ ≤ M * R ^ k * (2 * (j : ℝ)) ^ k * q ^ j := by
        have : 0 ≤ q := hq
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k hq hshort).const_mul
    (M * R ^ k * 2 ^ k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) _ hb
  filter_upwards with j
  unfold collisionTail
  positivity

/-- If all levels agree at time `a`, they agree on a time interval with `C R (t-a) < 1`. -/
lemma eq_zero_local (hu : IsSolutionOn B u T) {C M R : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsize : ∀ k t, t ∈ Icc 0 T → ‖u k t‖ ≤ M * R ^ k) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (hzero : ∀ i, u i a = 0) (hshort : C * R * (t - a) < 1)
    (k : ℕ) : u k t = 0 := by
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (collisionTail_tendsto_zero hM hR
    (mul_nonneg (mul_nonneg hC hR) (sub_nonneg.mpr hat)) hshort k)
  filter_upwards with j
  exact iterated_bound hu hC hB hsize ha j k hat ht fun i _ _ => hzero i

/-- Restarting on evenly spaced short intervals yields uniqueness of the zero-data solution
throughout the whole time interval. -/
lemma eq_zero_on (hu : IsSolutionOn B u T) {C M R : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsize : ∀ k t, t ∈ Icc 0 T → ‖u k t‖ ≤ M * R ^ k) (hzero : ∀ k, u k 0 = 0)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : u k t = 0 := by
  let δ := 1 / (C * R + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hshort : C * R * δ < 1 := by
    unfold δ
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hgrid (n : ℕ) : ∀ s ∈ Icc 0 T, s ≤ n * δ → ∀ i, u i s = 0 := by
    induction n with
    | zero =>
      intro s hs hsn i
      have he : s = 0 := le_antisymm (by simpa using hsn) hs.1
      simpa [he] using hzero i
    | succ n ih =>
      intro s hs hsn i
      by_cases h : s ≤ n * δ
      · exact ih s hs h i
      · have ha : 0 ≤ (n : ℝ) * δ := by positivity
        have hstep : s - n * δ ≤ δ := by push_cast at hsn; linarith
        exact eq_zero_local hu hC hM hR hB hsize ha (le_of_not_ge h) hs.2
          (ih _ ⟨ha, (le_of_not_ge h).trans hs.2⟩ le_rfl)
          ((mul_le_mul_of_nonneg_left hstep (mul_nonneg hC hR)).trans_lt hshort) i
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact hgrid n t ht ((div_lt_iff₀ hδ).mp hn).le k

/-- Two exponentially bounded mild solutions with common initial data coincide at every
hierarchy level for all times in the interval. -/
lemma unique_on (hu : IsSolutionOn B u T) (hv : IsSolutionOn B v T) {C M R : ℝ} (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsizeU : ∀ k t, t ∈ Icc 0 T → ‖u k t‖ ≤ M * R ^ k)
    (hsizeV : ∀ k t, t ∈ Icc 0 T → ‖v k t‖ ≤ M * R ^ k) (hinit : ∀ k, u k 0 = v k 0)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : u k t = v k t := by
  apply sub_eq_zero.mp
  apply eq_zero_on (hu.sub hv) hC (add_nonneg hM hM) hR hB _ _ k ht
  · intro i s hs
    apply (norm_sub_le _ _).trans
    rw [add_mul]
    exact add_le_add (hsizeU i s hs) (hsizeV i s hs)
  · intro i
    exact sub_eq_zero.mpr (hinit i)

end ColdAtoms.BoundedHierarchy
