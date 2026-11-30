/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BoseHubbard

/-!
# Finite-hopping Mott lobes in single-site mean-field theory

A normalized particle-hole variation determines the stability boundary and its unique tip.

## i. Overview

Use a homogeneous Gutzwiller product state on a regular lattice with coordination number
`Z` and hopping energy `t`. Its hopping energy per site is `-J |⟨b⟩|²` with `J = Z t`.
At integer filling `n = m + 1` the annihilation and creation operators connect the reference
state only to the occupations `m` and `m + 2`. We evaluate the full normalized variational
energy on these three levels, and derive its quadratic form in the particle and hole
amplitudes. The inverse site susceptibility is the boundary between a nonnegative form
and energy-lowering arbitrarily small real variations. The result concerns the local
mean-field instability. Finite-dimensional quantum fluctuations can change the many-body
phase boundary.

## ii. Key results

- `trialEnergy_sub_radial` gives the exact normalized energy change.
- `quadratic_stable_iff` finds the stability boundary by optimizing particle and hole mixing.
- `energy_lowering_above_boundary` gives arbitrarily small variations beyond that boundary.
- `trial_minimum_iff` characterizes the minimum of the full normalized three-level energy.
- `reduced_boundary_iff` expresses the boundary in units of the repulsion energy.
- `reducedBoundary_eq_tipHeight_iff` and `tipLocation_mem` characterize the maximum.

## iii. Table of contents

- A. Energy of a particle-hole variation
- B. Susceptibility and local instability
- C. The boundary and its tip

## iv. References

- K. Sheshadri et al., *Superfluid and insulating phases in an interacting-boson model*,
  Europhys. Lett. 22, 257 (1993). https://doi.org/10.1209/0295-5075/22/4/004
- D. van Oosten, P. van der Straten and H. T. C. Stoof, *Quantum phases in an optical lattice*,
  Phys. Rev. A 63, 053601 (2001). https://arxiv.org/abs/cond-mat/0011108
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoseHubbard.MeanField

open Real Set Filter Topology

/-! ## A. Energy of a particle-hole variation -/

/-- Unnormalized matrix element of the annihilation operator in the three-state trial vector
with real components `(h, 1, p)` about filling `n`. -/
def coherence (n : ℕ) (h p : ℝ) : ℝ := sqrt n * h + sqrt ((n : ℝ) + 1) * p

/-- Atomic energy cost of the particle and hole components, before normalization. -/
def excitationCost (H P h p : ℝ) : ℝ := H * h ^ 2 + P * p ^ 2

/-- Quadratic energy cost of a coherent on-site particle-hole direction. -/
def quadratic (n : ℕ) (H P J h p : ℝ) : ℝ := excitationCost H P h p - J * coherence n h p ^ 2

/-- Energy per site of the normalized homogeneous product state with on-site amplitudes
proportional to `(h, 1, p)` at occupations `m, m+1, m+2`. -/
def trialEnergy (U μ J : ℝ) (m : ℕ) (h p : ℝ) : ℝ :=
  (h ^ 2 * energy U μ m + energy U μ (m + 1) + p ^ 2 * energy U μ (m + 2)) /
    (1 + h ^ 2 + p ^ 2) - J * (coherence (m + 1) h p / (1 + h ^ 2 + p ^ 2)) ^ 2

/-- Atomic gaps in the interior of the filling-`m+1` plateau. -/
lemma atomic_gaps (U μ : ℝ) (m : ℕ) :
    energy U μ m - energy U μ (m + 1) = μ - U * m ∧
    energy U μ (m + 2) - energy U μ (m + 1) = U * ((m : ℝ) + 1) - μ := by
  constructor
  · linarith only [addition_energy U μ m]
  · simpa using addition_energy U μ (m + 1)

/-- Along a normalized radial variation, the leading term is the particle-hole quadratic
form and the numerator remainder is quartic in the displacement. -/
lemma trialEnergy_sub_radial (U μ J : ℝ) (m : ℕ) (h p r : ℝ) :
    trialEnergy U μ J m (r * h) (r * p) - energy U μ (m + 1) =
      r ^ 2 * (quadratic (m + 1) (μ - U * m) (U * ((m : ℝ) + 1) - μ) J h p +
        r ^ 2 * excitationCost (μ - U * m) (U * ((m : ℝ) + 1) - μ) h p * (h ^ 2 + p ^ 2)) /
          (1 + (r * h) ^ 2 + (r * p) ^ 2) ^ 2 := by
  obtain ⟨hh, hp⟩ := atomic_gaps U μ m
  rw [← hh, ← hp]
  unfold trialEnergy quadratic coherence excitationCost
  have hd : 0 < 1 + (r * h) ^ 2 + (r * p) ^ 2 := by positivity
  field_simp [hd.ne']
  ring

/-! ## B. Susceptibility and local instability -/

/-- Static susceptibility from the particle and hole gaps of an isolated filling-`n` site. -/
def susceptibility (n : ℕ) (H P : ℝ) : ℝ := (n : ℝ) / H + ((n : ℝ) + 1) / P

lemma susceptibility_pos (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) :
    0 < susceptibility n H P := by unfold susceptibility; positivity

/-- Weighted Cauchy-Schwarz bounds the hopping matrix element by the excitation cost. -/
lemma coherence_sq_le (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (h p : ℝ) :
    coherence n h p ^ 2 ≤ susceptibility n H P * excitationCost H P h p := by
  have ha := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hb := sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  have hid : (susceptibility n H P * excitationCost H P h p - coherence n h p ^ 2) * (H * P) =
      (sqrt n * P * p - sqrt ((n : ℝ) + 1) * H * h) ^ 2 := by
    unfold susceptibility excitationCost coherence
    field_simp [hH.ne', hP.ne']
    linear_combination (-H * P * h ^ 2 - P ^ 2 * p ^ 2) * ha +
      (-H ^ 2 * h ^ 2 - H * P * p ^ 2) * hb
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos hH hP)).mp (hid ▸ sq_nonneg _))

private lemma optimized_direction (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) :
    coherence n (sqrt n / H) (sqrt ((n : ℝ) + 1) / P) = susceptibility n H P ∧
    excitationCost H P (sqrt n / H) (sqrt ((n : ℝ) + 1) / P) = susceptibility n H P := by
  have ha := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hb := sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  unfold coherence susceptibility excitationCost
  constructor <;> field_simp [hH.ne', hP.ne'] <;> nlinarith only [ha, hb,
    congrArg (fun v : ℝ => P * v) ha, congrArg (fun v : ℝ => H * v) hb]

/-- All real particle-hole directions have nonnegative quadratic energy exactly up to
the inverse static susceptibility. -/
lemma quadratic_stable_iff (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (J : ℝ) :
    (∀ h p, 0 ≤ quadratic n H P J h p) ↔ J ≤ (susceptibility n H P)⁻¹ := by
  have hχ := susceptibility_pos n hH hP
  rw [← one_div, le_div_iff₀ hχ]
  constructor
  · intro hstable
    obtain ⟨hc, he⟩ := optimized_direction n hH hP
    have h := hstable (sqrt n / H) (sqrt ((n : ℝ) + 1) / P)
    rw [quadratic, hc, he] at h
    apply (mul_le_mul_iff_left₀ hχ).mp
    nlinarith only [h]
  · intro hJ h p
    apply sub_nonneg.mpr
    apply (mul_le_mul_iff_left₀ hχ).mp
    calc
      J * coherence n h p ^ 2 * susceptibility n H P =
          (J * susceptibility n H P) * coherence n h p ^ 2 := by ring
      _ ≤ 1 * coherence n h p ^ 2 := mul_le_mul_of_nonneg_right hJ (sq_nonneg _)
      _ ≤ excitationCost H P h p * susceptibility n H P := by
        simpa only [one_mul, mul_comm] using coherence_sq_le n hH hP h p

/-- Above the susceptibility threshold, some normalized trial states strictly lower the
energy for all sufficiently small positive displacements. -/
lemma energy_lowering_above_boundary {U μ J : ℝ} (m : ℕ) (hH : 0 < μ - U * m)
    (hP : 0 < U * ((m : ℝ) + 1) - μ)
    (hJ : (susceptibility (m + 1) (μ - U * m) (U * ((m : ℝ) + 1) - μ))⁻¹ < J) :
    ∃ h p : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), trialEnergy U μ J m (r * h) (r * p) < energy U μ (m + 1) := by
  let H := μ - U * m
  let P := U * ((m : ℝ) + 1) - μ
  have hbad : ¬∀ h p, 0 ≤ quadratic (m + 1) H P J h p :=
    fun h => hJ.not_ge ((quadratic_stable_iff _ hH hP _).mp h)
  push Not at hbad
  obtain ⟨h, p, hq⟩ := hbad
  refine ⟨h, p, ?_⟩
  let f : ℝ → ℝ := fun r => quadratic (m + 1) H P J h p +
    r ^ 2 * excitationCost H P h p * (h ^ 2 + p ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 < 0 := by simpa [f] using hq
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r < 0 :=
    (hf.continuousAt.tendsto.eventually (gt_mem_nhds hf0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hrpos
  apply sub_neg.mp
  rw [trialEnergy_sub_radial]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hrpos) hr) (by positivity)

/-- Throughout the stable region the number state minimizes the full normalized energy
on the three-state family. Beyond the boundary it is not even a local minimum. -/
lemma trial_minimum_iff {U μ : ℝ} (J : ℝ) (m : ℕ) (hH : 0 < μ - U * m)
    (hP : 0 < U * ((m : ℝ) + 1) - μ) :
    (∀ h p, energy U μ (m + 1) ≤ trialEnergy U μ J m h p) ↔
      J ≤ (susceptibility (m + 1) (μ - U * m) (U * ((m : ℝ) + 1) - μ))⁻¹ := by
  constructor
  · intro hmin
    by_contra! hJ
    obtain ⟨h, p, hv⟩ := energy_lowering_above_boundary m hH hP hJ
    obtain ⟨r, hr⟩ := hv.exists
    exact (hmin (r * h) (r * p)).not_gt hr
  · intro hJ h p
    have hquad := (quadratic_stable_iff _ hH hP J).mpr hJ h p
    have hcost : 0 ≤ excitationCost (μ - U * m) (U * ((m : ℝ) + 1) - μ) h p :=
      add_nonneg (mul_nonneg hH.le (sq_nonneg h)) (mul_nonneg hP.le (sq_nonneg p))
    have he := trialEnergy_sub_radial U μ J m h p 1
    simp only [one_mul, one_pow] at he
    apply sub_nonneg.mp
    rw [he]
    positivity

/-! ## C. The boundary and its tip -/

/-- For filling `n > 0` and reduced hole gap `x = μ/U - (n-1)`, the critical hopping
in units of `U` is `x(1-x)/(n+x)`. -/
def reducedBoundary (n : ℕ) (x : ℝ) : ℝ := x * (1 - x) / ((n : ℝ) + x)

/-- Normalizing the critical hopping by the on-site repulsion gives the Mott lobe curve. -/
lemma reduced_boundary_iff (n : ℕ) {U x : ℝ} (hU : 0 < U) (hx : x ∈ Ioo 0 1) (J : ℝ) :
    (∀ h p, 0 ≤ quadratic n (U * x) (U * (1 - x)) J h p) ↔ J / U ≤ reducedBoundary n x := by
  have hH := mul_pos hU hx.1
  have hP := mul_pos hU (sub_pos.mpr hx.2)
  have hχ : susceptibility n (U * x) (U * (1 - x)) =
      ((n : ℝ) + x) / (U * x * (1 - x)) := by
    unfold susceptibility
    field_simp [hU.ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  rw [quadratic_stable_iff _ hH hP, hχ, inv_div, div_le_iff₀ hU]
  rw [show U * x * (1 - x) / (n + x) = reducedBoundary n x * U by unfold reducedBoundary; ring]

/-- The reduced hole gap at the tip of the filling-`n` Mott lobe. -/
def tipLocation (n : ℕ) : ℝ := sqrt n / (sqrt n + sqrt ((n : ℝ) + 1))

/-- The largest critical value of `Z t / U` at filling `n`. -/
def tipHeight (n : ℕ) : ℝ := (sqrt ((n : ℝ) + 1) - sqrt n) ^ 2

lemma tipLocation_mem {n : ℕ} (hn : 0 < n) : tipLocation n ∈ Ioo 0 1 := by
  have ha : 0 < sqrt (n : ℝ) := sqrt_pos.mpr (by exact_mod_cast hn)
  have hb : 0 < sqrt ((n : ℝ) + 1) := by positivity
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- The chemical potential at the lobe tip satisfies `μ/U = √(n(n+1)) - 1`. -/
lemma tip_chemicalPotential (n : ℕ) :
    (n : ℝ) - 1 + tipLocation n = sqrt ((n : ℝ) * (n + 1)) - 1 := by
  have ha := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hb := sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  rw [tipLocation, sqrt_mul (Nat.cast_nonneg n)]
  field_simp
  linear_combination -sqrt ((n : ℝ) + 1) * ha - sqrt n * hb

private lemma tipHeight_eq_inv (n : ℕ) :
    tipHeight n = 1 / (sqrt n + sqrt ((n : ℝ) + 1)) ^ 2 := by
  have ha := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hb := sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  have h : (sqrt ((n : ℝ) + 1) - sqrt n) * (sqrt n + sqrt ((n : ℝ) + 1)) = 1 := by
    nlinarith only [ha, hb]
  unfold tipHeight
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_pow, h, one_pow]

/-- The gap from the lobe tip is a nonnegative square divided by positive factors. -/
lemma tipHeight_sub_reducedBoundary (n : ℕ) {x : ℝ} (hx : 0 < x) :
    tipHeight n - reducedBoundary n x =
      ((sqrt n + sqrt ((n : ℝ) + 1)) * x - sqrt n) ^ 2 /
        ((sqrt n + sqrt ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + x)) := by
  have ha := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hb := sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)
  rw [tipHeight_eq_inv, reducedBoundary]
  field_simp
  linear_combination (x - 1) * ha - x * hb

lemma reducedBoundary_le_tipHeight (n : ℕ) {x : ℝ} (hx : 0 < x) :
    reducedBoundary n x ≤ tipHeight n := by
  apply sub_nonneg.mp
  rw [tipHeight_sub_reducedBoundary n hx]
  positivity

/-- Equality with the maximum occurs only at the unique tip chemical potential. -/
lemma reducedBoundary_eq_tipHeight_iff (n : ℕ) {x : ℝ} (hx : 0 < x) :
    reducedBoundary n x = tipHeight n ↔ x = tipLocation n := by
  have hden : (sqrt n + sqrt ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + x) ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, tipHeight_sub_reducedBoundary n hx, div_eq_zero_iff, or_iff_left hden,
    sq_eq_zero_iff, sub_eq_zero, tipLocation, eq_div_iff (by positivity), mul_comm]

end ColdAtoms.BoseHubbard.MeanField
