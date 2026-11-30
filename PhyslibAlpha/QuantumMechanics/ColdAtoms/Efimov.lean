/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete scaling of three-boson Efimov levels

The unitary zero-range three-body channel gives a geometric tower accumulating at threshold.

## i. Overview

The hyperangular equation for three identical bosons fixes a dimensionless positive
exponent `s`. In the resonant zero-range model a short-distance phase specifies a
reference binding wave number `κ₀`. The bound-state quantization condition is
`sin(s log(κ₀/κ)) = 0`. We organize the levels on the shallow side `0 < κ ≤ κ₀`.
The conversion from squared binding wave number to binding energy is a fixed
positive prefactor. This formulation takes the effective hyperradial phase condition
as input.

## ii. Key results

- `existsUnique_exponent` proves existence and uniqueness of the positive hyperangular exponent.
- `quantized_iff` gives the complete sequence of roots of the phase condition at `κ ≤ κ₀`.
- `bindingEnergy_succ` gives the universal energy ratio.
- `tendsto_bindingEnergy` proves accumulation at the dissociation threshold.

## iii. Table of contents

- A. Hyperangular condition and hyperradial quantization
- B. Discrete scaling and accumulation

## iv. References

- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B 33, 563 (1970), https://doi.org/10.1016/0370-2693(70)90349-7.
- E. Braaten and H.-W. Hammer, *Universality in few-body systems with large scattering
  length*, Phys. Rep. 428, 259 (2006), https://arxiv.org/abs/cond-mat/0410417.
-/

@[expose] public noncomputable section

namespace ColdAtoms.Efimov

open Filter Real
open scoped Topology

/-!
## A. Hyperangular condition and hyperradial quantization
-/

/-- The positive exponent satisfies the zero-range hyperangular matching condition. -/
def IsExponent (s : ℝ) : Prop :=
  0 < s ∧ s * cosh (π * s / 2) = (8 / sqrt 3) * sinh (π * s / 6)

private lemma cosh_three_factor (x : ℝ) :
    cosh (3 * x) = cosh x * (1 + 4 * sinh x ^ 2) := by
  rw [cosh_three_mul]
  linear_combination 4 * cosh x * cosh_sq_sub_sinh_sq x

/-- The rescaled matching function on the positive hyperangle parameter `x = πs/6`. -/
def angularProfile (x : ℝ) : ℝ := x * cosh (3 * x) / sinh x

private lemma continuousOn_angularProfile : ContinuousOn angularProfile (Set.Ioi 0) := by
  unfold angularProfile
  exact (by fun_prop : Continuous (fun x : ℝ => x * cosh (3 * x))).continuousOn.div
    continuous_sinh.continuousOn (fun _ hx => (sinh_pos_iff.mpr hx).ne')

private lemma angularProfile_strictMono : StrictMonoOn angularProfile (Set.Ioi 0) := by
  have hfirst : StrictMonoOn (fun x : ℝ => x * cosh x / sinh x) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact (continuous_id.mul continuous_cosh).continuousOn.div continuous_sinh.continuousOn
        (fun _ hx => (sinh_pos_iff.mpr hx).ne')
    · intro x hx
      rw [interior_Ioi] at hx
      have hs := sinh_pos_iff.mpr hx
      have hd := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) hs.ne'
      change 0 < deriv (id * cosh / sinh) x
      rw [hd.deriv]
      apply div_pos _ (by positivity)
      simp only [id_eq, one_mul, Pi.mul_apply]
      have hp := lt_of_lt_of_le (self_lt_sinh_iff.mpr hx)
        (le_mul_of_one_le_right hs.le (one_le_cosh x))
      have hsq : x * cosh x ^ 2 - x * sinh x ^ 2 = x := by
        linear_combination x * cosh_sq_sub_sinh_sq x
      nlinarith
  intro x hx y hy hxy
  have hsx := sinh_pos_iff.mpr hx
  have hsy := sinh_pos_iff.mpr hy
  have hf : sinh x ^ 2 ≤ sinh y ^ 2 := by
    gcongr
    exact (sinh_lt_sinh.mpr hxy).le
  simp only [angularProfile, cosh_three_factor]
  have hprod (z : ℝ) :
      z * (cosh z * (1 + 4 * sinh z ^ 2)) / sinh z =
        (z * cosh z / sinh z) * (1 + 4 * sinh z ^ 2) := by ring
  rw [hprod, hprod]
  calc
    _ < (y * cosh y / sinh y) * (1 + 4 * sinh x ^ 2) :=
      mul_lt_mul_of_pos_right (hfirst hx hy hxy) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_pos (mul_pos hy (cosh_pos y)) hsy).le

private lemma angularProfile_tendsto : Tendsto angularProfile (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hc : Tendsto (fun x : ℝ => cosh (3 * x)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun x : ℝ => cosh (3 * x)) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h := hc.div hs one_ne_zero
  rw [div_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
  unfold angularProfile
  change cosh (3 * x) / (sinh x / x) = _
  rw [div_div_eq_mul_div, mul_comm]

private lemma le_angularProfile {x : ℝ} (hx : 0 < x) : x ≤ angularProfile x := by
  have hs := sinh_pos_iff.mpr hx
  apply (le_div_iff₀ hs).2
  rw [cosh_three_factor]
  have hcosh := le_mul_of_one_le_right (cosh_pos x).le
    (show 1 ≤ 1 + 4 * sinh x ^ 2 by linarith [sq_nonneg (sinh x)])
  exact mul_le_mul_of_nonneg_left ((@sinh_lt_cosh x).le.trans hcosh) hx.le

/-- The zero-range three-boson hyperangular equation has exactly one positive solution. -/
lemma existsUnique_exponent : ∃! s : ℝ, IsExponent s := by
  let C := 4 * π / (3 * sqrt 3)
  have hC : 1 < C := by
    have hs : sqrt (3 : ℝ) < 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    exact (lt_div_iff₀ (by positivity)).2 (by linarith [pi_gt_three])
  have hev := angularProfile_tendsto.eventually (gt_mem_nhds hC)
  obtain ⟨a, ha, hCa⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have ha' : 0 < a := ha
  let b := max a C
  have hab : a ≤ b := le_max_left _ _
  have hb : 0 < b := ha'.trans_le hab
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hab
    (continuousOn_angularProfile.mono (fun _ ht => ha'.trans_le ht.1))
    (show C ∈ Set.Icc (angularProfile a) (angularProfile b) from
      ⟨hCa.le, (le_max_right _ _).trans (le_angularProfile hb)⟩)
  have hx' : 0 < x := ha'.trans_le hx.1
  have hequiv {s : ℝ} (hs : 0 < s) :
      IsExponent s ↔ angularProfile (π * s / 6) = C := by
    have hp : 0 < π * s / 6 := by positivity
    have hadj : 3 * (π * s / 6) = π * s / 2 := by ring
    unfold IsExponent angularProfile
    rw [and_iff_right hs, hadj, div_eq_iff (sinh_pos_iff.mpr hp).ne']
    constructor <;> intro h
    · rw [show π * s / 6 * cosh (π * s / 2) = π / 6 * (s * cosh (π * s / 2)) by ring, h]
      dsimp [C]
      field_simp
      ring
    · apply (mul_right_inj' (show π / 6 ≠ 0 by positivity)).1
      rw [show π / 6 * (s * cosh (π * s / 2)) = π * s / 6 * cosh (π * s / 2) by ring, h]
      dsimp [C]
      field_simp
      ring
  let s := 6 * x / π
  have hs : 0 < s := by dsimp [s]; positivity
  have hsx : π * s / 6 = x := by dsimp [s]; field_simp
  refine ⟨s, (hequiv hs).2 (hsx ▸ heq), ?_⟩
  intro t ht
  have ht' : 0 < π * t / 6 := by have := ht.1; positivity
  have htx := angularProfile_strictMono.injOn ht' hx' ((hequiv ht.1).1 ht |>.trans heq.symm)
  rw [← hsx] at htx
  linarith [mul_left_cancel₀ pi_ne_zero (show π * t = π * s by linarith)]

/-- The universal positive scaling exponent for three equal-mass resonant bosons. -/
def exponent : ℝ := Classical.choose existsUnique_exponent.exists

/-- The universal exponent satisfies the three-boson matching condition. -/
lemma exponent_spec : IsExponent exponent :=
  Classical.choose_spec existsUnique_exponent.exists

/-- The regular three-boson hyperangular mode that vanishes at `α = π/2`. -/
def angularMode (s α : ℝ) : ℝ := sinh (s * (π / 2 - α))

@[simp]
lemma angularMode_pi_div_two (s : ℝ) : angularMode s (π / 2) = 0 := by
  simp [angularMode]

private lemma deriv_angularMode (s : ℝ) :
    deriv (angularMode s) = fun α => -s * cosh (s * (π / 2 - α)) := by
  funext α
  unfold angularMode
  have hd := (((hasDerivAt_const α (π / 2)).sub (hasDerivAt_id α)).const_mul s).sinh
  convert hd.deriv using 1
  · rfl
  · change -s * cosh (s * (π / 2 - α)) = cosh (s * (π / 2 - α)) * (s * (0 - 1))
    ring

/-- The regular mode satisfies the interior hyperangular equation with negative separation
eigenvalue `-s²`. -/
lemma angularMode_equation (s α : ℝ) :
    deriv (deriv (angularMode s)) α = s ^ 2 * angularMode s α := by
  rw [deriv_angularMode, angularMode]
  have harg := ((hasDerivAt_const α (π / 2)).sub (hasDerivAt_id α)).const_mul s
  have hd := harg.cosh.const_mul (-s)
  convert hd.deriv using 1
  · rfl
  · change s ^ 2 * sinh (s * (π / 2 - α)) =
      -s * (sinh (s * (π / 2 - α)) * (s * (0 - 1)))
    ring

/-- For a positive exponent the resonant Bethe–Peierls contact condition on the regular
mode is equivalent to the matching equation. -/
lemma angularMode_contact_iff {s : ℝ} (hs : 0 < s) :
    deriv (angularMode s) 0 + 8 / sqrt 3 * angularMode s (π / 3) = 0 ↔ IsExponent s := by
  rw [IsExponent, and_iff_right hs, deriv_angularMode]
  simp only [angularMode, sub_zero]
  rw [show π / 2 - π / 3 = π / 6 by ring, show s * (π / 2) = π * s / 2 by ring,
    show s * (π / 6) = π * s / 6 by ring]
  constructor <;> intro h <;> linarith

/-- Dimensionless hyperradial phase relative to the chosen reference level. -/
def phase (s κ₀ κ : ℝ) : ℝ := s * log (κ₀ / κ)

/-- Momentum scale factor between adjacent shallow trimers. -/
def momentumRatio (s : ℝ) : ℝ := exp (-π / s)

/-- Binding wave number of the `n`th shallower level relative to `κ₀`. -/
def waveNumber (s κ₀ : ℝ) (n : ℕ) : ℝ := κ₀ * momentumRatio s ^ n

lemma waveNumber_eq_exp (s κ₀ : ℝ) (n : ℕ) :
    waveNumber s κ₀ n = κ₀ * exp (-(↑n * π / s)) := by
  rw [waveNumber, momentumRatio, ← exp_nat_mul]
  congr 2
  ring

lemma momentumRatio_mem_Ioo {s : ℝ} (hs : 0 < s) : momentumRatio s ∈ Set.Ioo 0 1 :=
  ⟨exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hs)⟩

lemma phase_waveNumber {s κ₀ : ℝ} (hs : 0 < s) (h₀ : 0 < κ₀) (n : ℕ) :
    phase s κ₀ (waveNumber s κ₀ n) = (n : ℝ) * π := by
  rw [phase, waveNumber_eq_exp, log_div h₀.ne' (mul_pos h₀ (exp_pos _)).ne',
    log_mul h₀.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

/-- The quantization condition on the shallow side singles out exactly the geometric tower. -/
lemma quantized_iff {s κ₀ κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hle : κ ≤ κ₀) :
    sin (phase s κ₀ κ) = 0 ↔ ∃! n : ℕ, κ = waveNumber s κ₀ n := by
  have h₀ := hκ.trans_le hle
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp h
    have hphase : 0 ≤ phase s κ₀ κ := by
      exact mul_nonneg hs.le (Real.log_nonneg ((le_div_iff₀ hκ).2 (by simpa using hle)))
    have hz₀ : 0 ≤ z := by
      exact_mod_cast (show 0 ≤ (z : ℝ) by
        by_contra! hz'
        linarith [mul_neg_of_neg_of_pos hz' pi_pos])
    let n := z.toNat
    have hnz : (n : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz₀
    have hn : phase s κ₀ κ = (n : ℝ) * π := by rw [hnz]; linarith
    have hlog : log (κ₀ / κ) = (n : ℝ) * π / s := by
      apply (eq_div_iff hs.ne').2
      simpa [phase, mul_comm] using hn
    have hdiv : κ₀ / κ = exp ((n : ℝ) * π / s) := by rw [← hlog, exp_log (div_pos h₀ hκ)]
    refine ⟨n, ?_, ?_⟩
    · show κ = waveNumber s κ₀ n
      rw [waveNumber_eq_exp, exp_neg, ← hdiv]
      field_simp
    · intro m hm
      have hmp : phase s κ₀ κ = (m : ℝ) * π := by rw [hm, phase_waveNumber hs h₀]
      have hmn : (m : ℝ) = n := (mul_left_inj' pi_ne_zero).mp (hmp.symm.trans hn)
      exact_mod_cast hmn
  · rintro ⟨n, rfl, _⟩
    rw [phase_waveNumber hs h₀, Real.sin_nat_mul_pi]

/-!
## B. Discrete scaling and accumulation
-/

/-- Positive binding energy, with the prefactor fixed by units and the mass convention. -/
def bindingEnergy (prefactor s κ₀ : ℝ) (n : ℕ) : ℝ :=
  prefactor * waveNumber s κ₀ n ^ 2

/-- Each shallow trimer has binding energy smaller by the universal factor `exp(-2π/s)`. -/
lemma bindingEnergy_succ (prefactor s κ₀ : ℝ) (n : ℕ) :
    bindingEnergy prefactor s κ₀ (n + 1) = exp (-2 * π / s) * bindingEnergy prefactor s κ₀ n := by
  have hsq : momentumRatio s ^ 2 = exp (-2 * π / s) := by
    rw [momentumRatio, ← exp_nat_mul]
    congr 1
    ring
  rw [← hsq]
  simp only [bindingEnergy, waveNumber, pow_succ _ n]
  ring

/-- A positive reference wave number and prefactor give distinct binding energies. -/
lemma bindingEnergy_strictAnti {prefactor s κ₀ : ℝ} (hc : 0 < prefactor) (hs : 0 < s)
    (h₀ : 0 < κ₀) : StrictAnti (bindingEnergy prefactor s κ₀) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [bindingEnergy_succ]
  have hfactor : exp (-2 * π / s) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) pi_pos) hs)
  have hn : 0 < bindingEnergy prefactor s κ₀ n := by
    unfold bindingEnergy waveNumber momentumRatio
    positivity
  exact mul_lt_of_lt_one_left hn hfactor

/-- The Efimov tower has levels arbitrarily close to the dissociation threshold. -/
lemma tendsto_bindingEnergy (prefactor : ℝ) {s : ℝ} (hs : 0 < s) (κ₀ : ℝ) :
    Tendsto (bindingEnergy prefactor s κ₀) atTop (𝓝 0) := by
  have hr := momentumRatio_mem_Ioo hs
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  have hw : Tendsto (waveNumber s κ₀) atTop (𝓝 0) := by
    unfold waveNumber
    simpa using hp.const_mul κ₀
  unfold bindingEnergy
  simpa using (hw.pow 2).const_mul prefactor

end ColdAtoms.Efimov
