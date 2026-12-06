/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.RotatingVariational
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vortex nucleation in the lowest Landau level

Near the centrifugal limit `Ω → ω` a weakly interacting rotating condensate lives in the lowest
Landau level (LLL). There the rotating Gross–Pitaevskii energy is an explicit quartic form in
the Fock coefficients, and the questions left open for the full functional in
`RotatingEnergyDensity` (`CriticalBelowTrap`, `SingleQuantumJump`, and Seiringer's conjecture
that the critical frequencies increase) can be settled for the reduced model.

## i. Overview

With `ħ = m = 1` and trap frequency `ω`, take the LLL basis `φ_m = z^m e^{-|z|²/2} / √(π m!)`
(lengths in units of `1/√ω`; we keep the oscillator scale implicit). For
`φ = Σ c_m φ_m`, normalized, the rotating energy is

`E_Ω(φ) = ω + (ω - Ω) Σ m |c_m|² + (g/2) Σ_{a+b=c+d} c̄_a c̄_b c_c c_d V_{abcd}`,

with `V_{abcd} = (a+b)! / (π 2^{a+b+1} √(a! b! c! d!))`. The radial Gaussian integral behind
`V` is `∫₀^∞ r^{2k+1} e^{-2r²} dr = k! / 2^{k+2}` (`integral_radial`); the angular reduction
to the Fock coefficients is the input of the model.

**Single-mode states.** For the vortex states `φ_m` the interaction is
`I_m = V_{mmmm} = (2m)! / (π 2^{2m+1} (m!)²)`, which obeys `I_{m+1} = I_m (2m+1)/(2m+2)`. The
gaps `Δ_m = I_m - I_{m+1} = I_m / (2m+2)` decrease strictly, so `m ↦ E_Ω(φ_m)` is convex and its
minimizer moves up one quantum at a time, at the transition frequencies
`Ω_m = ω - g Δ_m / 2`, which **increase strictly** in `m` (the single-mode version of
Seiringer's conjecture). In particular the critical frequency is
`Ω_c = Ω_0 = ω - g / (8π) < ω` and just above it the minimizer carries exactly one quantum.

**Splitting of the doubly quantized vortex.** The pure state `φ₂` is not the energy minimizer at
its own angular momentum: mixing in `φ₀` and `φ₄` with opposite signs keeps the norm and
`L = 2` and strictly lowers the interaction, because of the pair-scattering term
`V_{2204} = 3 / (16 π √6)`. So, whatever `Ω` and `g > 0`, the doubly quantized vortex is
energetically unstable towards splitting, and the single-mode picture above is exact only for
`m ≤ 1`.

## ii. Key results

- `integral_radial` : `∫₀^∞ r^{2k+1} e^{-2r²} dr = k! / 2^{k+2}`.
- `selfInteraction_succ_lt`, `gap_strictAnti` : the interaction and its gaps decrease.
- `transition_strictMono` : the transition frequencies increase.
- `isMinimizer_zero_iff`, `isMinimizer_succ_iff` : the staircase of single-mode minimizers.
- `criticalFrequency_eq` and `criticalFrequency_lt` : `Ω_c = ω - g / (8π) < ω`.
- `single_quantum_jump` : just above `Ω_c` the minimizer has `L = 1`.
- `doublyQuantized_splits` : the `L = 2` vortex lowers its energy by splitting.

## iii. Table of contents

- A. The radial Gaussian integral
- B. Single-mode interaction energies
- C. The staircase of minimizers
- D. Critical frequency and the first quantum
- E. Splitting of the doubly quantized vortex

## iv. References

- D. A. Butts and D. S. Rokhsar, *Predicted signatures of rotating Bose–Einstein condensates*,
  Nature 397 (1999), 327–329. https://doi.org/10.1038/16865
- A. Aftalion, X. Blanc and J. Dalibard, *Vortex patterns in a fast rotating Bose–Einstein
  condensate*, Phys. Rev. A 71 (2005), 023611.
- R. Seiringer, *Gross–Pitaevskii theory of the rotating Bose gas*, Comm. Math. Phys. 229
  (2002), 491–509.
- Y. Kawaguchi and T. Ohmi, *Splitting instability of a multiply charged vortex in a
  Bose–Einstein condensate*, Phys. Rev. A 70 (2004), 043610.
-/

@[expose] public noncomputable section

namespace ColdAtoms.LowestLandauLevel

open Real MeasureTheory Set

/-! ## A. The radial Gaussian integral -/

/-- **Radial Gaussian moments.** `∫₀^∞ r^{2k+1} e^{-2r²} dr = k! / 2^{k+2}`. -/
lemma integral_radial (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * (k : ℝ) + 1) * exp (-2 * x ^ (2 : ℝ)) =
      k.factorial / 2 ^ (k + 2) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  have h1 : (2 * (k : ℝ) + 1 + 1) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : -(2 * (k : ℝ) + 1 + 1) / 2 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, rpow_neg (by norm_num), rpow_natCast, Nat.cast_succ, Gamma_nat_eq_factorial]
  rw [pow_succ, pow_succ, pow_succ]
  field_simp

/-! ## B. Single-mode interaction energies -/

/-- The interaction energy `I_m = ∫ |φ_m|⁴ = (2m)! / (π 2^{2m+1} (m!)²)` of the vortex state
`φ_m`, defined by `I₀ = 1/(2π)` and `I_{m+1} = I_m (2m+1)/(2m+2)`. -/
def selfInteraction : ℕ → ℝ
  | 0 => 1 / (2 * π)
  | m + 1 => selfInteraction m * ((2 * m + 1) / (2 * m + 2))

lemma selfInteraction_pos : ∀ m, 0 < selfInteraction m
  | 0 => by simp only [selfInteraction]; positivity
  | m + 1 => by simp only [selfInteraction]; have := selfInteraction_pos m; positivity

lemma selfInteraction_succ (m : ℕ) :
    selfInteraction (m + 1) = selfInteraction m * ((2 * m + 1) / (2 * m + 2)) := rfl

/-- Faster-rotating vortex states are more dilute: `I_{m+1} < I_m`. -/
lemma selfInteraction_succ_lt (m : ℕ) : selfInteraction (m + 1) < selfInteraction m := by
  rw [selfInteraction_succ]
  have := selfInteraction_pos m
  have : (2 * (m : ℝ) + 1) / (2 * m + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- The gap `Δ_m = I_m - I_{m+1}`. -/
def gap (m : ℕ) : ℝ := selfInteraction m - selfInteraction (m + 1)

lemma gap_eq (m : ℕ) : gap m = selfInteraction m / (2 * m + 2) := by
  rw [gap, selfInteraction_succ]
  field_simp
  ring

lemma gap_pos (m : ℕ) : 0 < gap m := sub_pos.2 (selfInteraction_succ_lt m)

/-- **Convexity.** The gaps decrease strictly. -/
lemma gap_succ_lt (m : ℕ) : gap (m + 1) < gap m := by
  rw [gap_eq, gap_eq, selfInteraction_succ]
  have := selfInteraction_pos m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : selfInteraction m * ((2 * m + 1) / (2 * m + 2)) * (2 * m + 2) =
      selfInteraction m * (2 * m + 1) := by field_simp
  nlinarith

lemma gap_strictAnti : StrictAnti gap := strictAnti_nat_of_succ_lt gap_succ_lt

lemma gap_zero : gap 0 = 1 / (4 * π) := by
  rw [gap_eq, selfInteraction]; field_simp; ring

/-! ## C. The staircase of minimizers -/

variable (ω g : ℝ)

/-- The lab-frame LLL energy `ω (1 + m) + (g/2) I_m` of the vortex state `φ_m`. -/
def energy (m : ℕ) : ℝ := ω * (1 + m) + g / 2 * selfInteraction m

/-- The angular momentum `m` of `φ_m`. -/
def angularMomentum (m : ℕ) : ℝ := m

/-- The transition frequency `Ω_m = ω - g Δ_m / 2` from `φ_m` to `φ_{m+1}`. -/
def transition (m : ℕ) : ℝ := ω - g / 2 * gap m

variable {ω g}

/-- **The transition frequencies increase** (Seiringer's conjecture, single-mode LLL version). -/
lemma transition_strictMono (hg : 0 < g) : StrictMono (transition ω g) := fun a b h => by
  unfold transition
  have := gap_strictAnti h
  nlinarith

local notation "E" => RotatingVariational.rotEnergy (energy ω g) angularMomentum

lemma rotEnergy_succ_sub (Ω : ℝ) (m : ℕ) :
    E Ω (m + 1) - E Ω m = transition ω g m - Ω := by
  simp only [RotatingVariational.rotEnergy, energy, angularMomentum, transition, gap]
  push_cast
  ring

private lemma le_up {Ω : ℝ} (hg : 0 < g) {m : ℕ} (hm : Ω ≤ transition ω g m) :
    ∀ j, E Ω m ≤ E Ω (m + j)
  | 0 => le_rfl
  | j + 1 => by
    have h := le_up hg hm j
    have hs := rotEnergy_succ_sub (ω := ω) (g := g) Ω (m + j)
    have := (transition_strictMono (ω := ω) hg).monotone (Nat.le_add_right m j)
    rw [← add_assoc]
    linarith

private lemma le_down {Ω : ℝ} (hg : 0 < g) {m : ℕ} (hm : transition ω g m ≤ Ω) :
    ∀ j, j ≤ m + 1 → E Ω (m + 1) ≤ E Ω (m + 1 - j)
  | 0, _ => le_rfl
  | j + 1, hj => by
    have h := le_down hg hm j (by omega)
    obtain ⟨k, hk⟩ : ∃ k, m + 1 - j = k + 1 := ⟨m - j, by omega⟩
    have hk' : m + 1 - (j + 1) = k := by omega
    rw [hk']
    rw [hk] at h
    have hs := rotEnergy_succ_sub (ω := ω) (g := g) Ω k
    have := (transition_strictMono (ω := ω) hg).monotone (show k ≤ m by omega)
    linarith

/-- **Bottom step.** `φ₀` minimizes the single-mode rotating energy iff `Ω ≤ Ω₀`. -/
lemma isMinimizer_zero_iff (hg : 0 < g) (Ω : ℝ) :
    RotatingVariational.IsMinimizer (energy ω g) angularMomentum Ω 0 ↔
      Ω ≤ transition ω g 0 := by
  constructor
  · intro h
    have := h 1
    have hs := rotEnergy_succ_sub (ω := ω) (g := g) Ω 0
    simp only [zero_add] at hs
    linarith
  · intro h n
    simpa using le_up hg h n

/-- **The staircase.** `φ_{m+1}` minimizes the single-mode rotating energy iff
`Ω_m ≤ Ω ≤ Ω_{m+1}`: the angular momentum of minimizers rises one quantum at a time. -/
lemma isMinimizer_succ_iff (hg : 0 < g) (Ω : ℝ) (m : ℕ) :
    RotatingVariational.IsMinimizer (energy ω g) angularMomentum Ω (m + 1) ↔
      transition ω g m ≤ Ω ∧ Ω ≤ transition ω g (m + 1) := by
  constructor
  · intro h
    have h1 := h m
    have h2 := h (m + 2)
    have s1 := rotEnergy_succ_sub (ω := ω) (g := g) Ω m
    have s2 := rotEnergy_succ_sub (ω := ω) (g := g) Ω (m + 1)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ n
    rcases le_or_gt (m + 1) n with hn | hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact le_up hg h2 j
    · have := le_down hg h1 (m + 1 - n) (by omega)
      rwa [show m + 1 - (m + 1 - n) = n by omega] at this

/-! ## D. Critical frequency and the first quantum -/

/-- The first transition frequency is `Ω₀ = ω - g / (8π)`. -/
lemma transition_zero : transition ω g 0 = ω - g / (8 * π) := by
  rw [transition, gap_zero]; field_simp; ring

/-- **Critical frequency in the LLL.** If `g ≤ 8π ω`, so that the non-rotating minimizer is
`φ₀`, the critical frequency of the single-mode model is `Ω_c = Ω₀ = ω - g / (8π)`. -/
theorem criticalFrequency_eq (hg : 0 < g) (h0 : 0 ≤ transition ω g 0) :
    RotatingVariational.criticalFrequency (energy ω g) angularMomentum = transition ω g 0 := by
  have hmin0 := (isMinimizer_zero_iff hg 0).2 h0
  have hb : BddBelow (Set.range (energy ω g)) :=
    ⟨energy ω g 0, Set.forall_mem_range.2 fun n => by
      simpa [RotatingVariational.rotEnergy] using hmin0 n⟩
  have he0 : RotatingVariational.groundEnergy (energy ω g) angularMomentum 0 = energy ω g 0 := by
    rw [hmin0.groundEnergy_eq]; simp [RotatingVariational.rotEnergy]
  have hL1 : (0 : ℝ) < angularMomentum 1 := by simp [angularMomentum]
  have : Nonempty {φ : ℕ // 0 < angularMomentum φ} := ⟨⟨1, hL1⟩⟩
  apply le_antisymm
  · refine (RotatingVariational.criticalFrequency_le hb hL1).trans (le_of_eq ?_)
    rw [he0]
    have := rotEnergy_succ_sub (ω := ω) (g := g) 0 0
    simp only [RotatingVariational.rotEnergy, zero_add] at this
    simp only [angularMomentum, Nat.cast_one, div_one]
    linarith
  · refine le_ciInf fun ⟨n, hn⟩ => ?_
    rw [le_div_iff₀ hn, he0]
    have := (isMinimizer_zero_iff hg (transition ω g 0)).2 le_rfl n
    simp only [RotatingVariational.rotEnergy, angularMomentum, Nat.cast_zero, mul_zero,
      sub_zero] at this ⊢
    linarith

/-- **`Ω_c < ω` in the LLL.** -/
lemma criticalFrequency_lt (hg : 0 < g) (h0 : 0 ≤ transition ω g 0) :
    RotatingVariational.criticalFrequency (energy ω g) angularMomentum < ω := by
  rw [criticalFrequency_eq hg h0, transition_zero]
  have : 0 < g / (8 * π) := by positivity
  linarith

/-- **The first vortex carries one quantum.** Between `Ω_c = Ω₀` and `Ω₁ > Ω₀` the minimizer of
the single-mode LLL energy is `φ₁`, with angular momentum exactly `1`. -/
lemma single_quantum_jump (hg : 0 < g) {Ω : ℝ}
    (h₀ : transition ω g 0 < Ω) (h₁ : Ω ≤ transition ω g 1) {n : ℕ}
    (hn : RotatingVariational.IsMinimizer (energy ω g) angularMomentum Ω n) :
    angularMomentum n = 1 := by
  rcases n with _ | m
  · exact absurd ((isMinimizer_zero_iff hg Ω).1 hn) (not_le.2 h₀)
  · obtain ⟨a, b⟩ := (isMinimizer_succ_iff hg Ω m).1 hn
    rcases m with _ | m
    · simp [angularMomentum]
    · have := (transition_strictMono (ω := ω) hg) (show 1 < m + 1 + 0 + 1 by omega)
      simp only [add_zero] at this
      linarith

/-! ## E. Splitting of the doubly quantized vortex -/

/-- `V_{0202} = 1 / (8π)`. -/
def v02 : ℝ := 1 / (8 * π)
/-- `V_{0404} = 1 / (32π)`. -/
def v04 : ℝ := 1 / (32 * π)
/-- `V_{2424} = 15 / (128π)`. -/
def v24 : ℝ := 15 / (128 * π)
/-- The pair-scattering element `V_{2204} = 3 / (16 π √6)`. -/
def v2204 : ℝ := 3 / (16 * π * √6)

/-- The LLL interaction `∫ |c₀ φ₀ + c₂ φ₂ + c₄ φ₄|⁴` for real coefficients: the sum over
`a + b = c + d` of the products `c_a c_b c_c c_d V_{abcd}`. -/
def quartic (c₀ c₂ c₄ : ℝ) : ℝ :=
  c₀ ^ 4 * selfInteraction 0 + c₂ ^ 4 * selfInteraction 2 + c₄ ^ 4 * selfInteraction 4 +
    4 * c₀ ^ 2 * c₂ ^ 2 * v02 + 4 * c₀ ^ 2 * c₄ ^ 2 * v04 + 4 * c₂ ^ 2 * c₄ ^ 2 * v24 +
    4 * c₀ * c₂ ^ 2 * c₄ * v2204

/-- The rotating LLL energy of `c₀ φ₀ + c₂ φ₂ + c₄ φ₄`. -/
def rotEnergy3 (ω g Ω c₀ c₂ c₄ : ℝ) : ℝ :=
  ω + (ω - Ω) * (2 * c₂ ^ 2 + 4 * c₄ ^ 2) + g / 2 * quartic c₀ c₂ c₄

lemma selfInteraction_two : selfInteraction 2 = 3 / (16 * π) := by
  simp only [selfInteraction]; push_cast; field_simp; ring

lemma selfInteraction_four : selfInteraction 4 = 35 / (256 * π) := by
  simp only [selfInteraction]; push_cast; field_simp; ring

/-- The first-order coefficient of the splitting: `4 (V₀₂₀₂ + V₂₄₂₄ - V₂₂₂₂ - V₂₂₀₄) < 0`. -/
lemma splitting_slope_neg :
    4 * (v02 + v24 - selfInteraction 2 - v2204) < 0 := by
  rw [selfInteraction_two, v02, v24, v2204]
  have h6 : √6 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6p : 0 < √6 := by positivity
  have hπ := pi_pos
  have : 1 / (8 * π) + 15 / (128 * π) - 3 / (16 * π) - 3 / (16 * π * √6) =
      (7 * √6 - 24) / (128 * π * √6) := by field_simp; ring
  rw [this]
  have : 7 * √6 - 24 < 0 := by linarith
  have : 0 < 128 * π * √6 := by positivity
  have := div_neg_of_neg_of_pos ‹7 * √6 - 24 < 0› this
  linarith

/-- The first-order coefficient `A` of the splitting. -/
def splitA : ℝ := 4 * (v02 + v24 - selfInteraction 2 - v2204)

/-- The second-order coefficient `B` of the splitting. -/
def splitB : ℝ := selfInteraction 0 + selfInteraction 4 + 4 * selfInteraction 2 - 8 * v02 +
  4 * v04 - 8 * v24 + 8 * v2204

/-- Along the splitting family, `∫|φ|⁴ - ∫|φ₂|⁴ = a² (A + B a²)` with `a² = s`. -/
lemma quartic_split (a b : ℝ) (hb : b ^ 2 = 1 - 2 * a ^ 2) :
    quartic a b (-a) - quartic 0 1 0 = a ^ 2 * (splitA + splitB * a ^ 2) := by
  simp only [quartic, splitA, splitB]
  linear_combination (selfInteraction 2 * (b ^ 2 + 1 - 2 * a ^ 2) +
    4 * a ^ 2 * (v02 + v24 - v2204)) * hb

/-- **Splitting of the doubly quantized vortex.** For every trap, rotation and `g > 0` there are
states `√s φ₀ + √(1 - 2s) φ₂ - √s φ₄` (`0 < s < s₀`), normalized and with angular momentum
exactly `2`, whose rotating LLL energy is strictly below that of the pure vortex `φ₂`. -/
theorem doublyQuantized_splits (ω Ω : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ s₀ > 0, ∀ s, 0 < s → s < s₀ →
      (√s) ^ 2 + (√(1 - 2 * s)) ^ 2 + (-√s) ^ 2 = 1 ∧
      2 * (√(1 - 2 * s)) ^ 2 + 4 * (-√s) ^ 2 = 2 ∧
      rotEnergy3 ω g Ω (√s) (√(1 - 2 * s)) (-√s) < rotEnergy3 ω g Ω 0 1 0 := by
  have hA : splitA < 0 := splitting_slope_neg
  refine ⟨min (1 / 4) (-splitA / (|splitB| + 1)), lt_min (by norm_num) (div_pos (by linarith)
    (by positivity)), fun s hs hs₀ => ?_⟩
  have hs4 : s < 1 / 4 := hs₀.trans_le (min_le_left _ _)
  have hsB : s < -splitA / (|splitB| + 1) := hs₀.trans_le (min_le_right _ _)
  have e1 : √s ^ 2 = s := sq_sqrt hs.le
  have e2 : √(1 - 2 * s) ^ 2 = 1 - 2 * s := sq_sqrt (by linarith)
  refine ⟨by rw [neg_sq, e1, e2]; ring, by rw [neg_sq, e1, e2]; ring, ?_⟩
  have key := quartic_split (√s) (√(1 - 2 * s)) (by rw [e1, e2])
  rw [e1] at key
  have hneg : splitA + splitB * s < 0 := by
    have : splitB * s ≤ |splitB| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs.le
    have : (|splitB| + 1) * s < -splitA := by rwa [lt_div_iff₀' (by positivity)] at hsB
    nlinarith
  have : quartic (√s) (√(1 - 2 * s)) (-√s) < quartic 0 1 0 := by nlinarith
  unfold rotEnergy3
  rw [neg_sq, e1, e2]
  nlinarith

end ColdAtoms.LowestLandauLevel
