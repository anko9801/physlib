/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Excited-state saturation in an ideal Bose gas

The semiclassical number equation gives a sharp threshold for ground-state occupation.

## i. Overview

For an ideal gas with continuum density of states proportional to `E^(s - 1)`, the
thermal integral in reduced energy equals `Γ(s) g_s(z)`. Here `z` is
fugacity relative to the ground level, `θ` is temperature in units of a chosen energy
scale divided by Boltzmann's constant, and `A > 0` incorporates the density-of-states
prefactor and `Γ(s)` in the number equation `Nex = A θ^s g_s(z)`. The Bose function
`g_s` is defined by its fugacity series. We prove exactly
when that series has finite capacity at unit fugacity. Below the capacity the number
equation has a unique fugacity, while excess population at saturation gives the
condensate fraction. For a free quadratic gas in a three-dimensional box `s = 3/2`.
For a three-dimensional harmonic trap in the semiclassical limit `s = 3`.

## ii. Key results

- `summable_boseTerm_one_iff` and `tendsto_partialSum_atTop` give the capacity criterion.
- `existsUnique_fugacity` solves the normalized number equation up to saturation.
- `integral_boseOccupation` evaluates the continuum density-of-states integral.
- `condensateNumber_pos_iff` and `condensateFraction_below` identify the onset and fraction.
- `existsUnique_equilibrium` solves particle balance with ground-state saturation.

## iii. Table of contents

- A. The Bose function
- B. Integrating the continuum density of states
- C. The critical temperature
- D. Equilibrium with number conservation

## iv. References

- W. Ketterle and N. J. van Druten, *Bose-Einstein condensation of a finite number of particles
  trapped in one or three dimensions*, Phys. Rev. A 54, 656 (1996).
  https://doi.org/10.1103/PhysRevA.54.656
- M. Holzmann et al., *Superfluid transition of homogeneous and trapped two-dimensional Bose
  gases*, Proc. Natl. Acad. Sci. USA 104, 1476 (2007). See the semiclassical number equation.
  https://doi.org/10.1073/pnas.0609957104
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoseGas

open Filter Set

/-! ## A. The Bose function -/

/-- The positive-index fugacity series starts with the term `z` at `n = 0`. -/
def boseTerm (s z : ℝ) (n : ℕ) : ℝ := z ^ (n + 1) / ((n : ℝ) + 1) ^ s

/-- The Bose function `g_s(z)`, used on its domain of summability. -/
def boseFunction (s z : ℝ) : ℝ := ∑' n, boseTerm s z n

/-- The excited-state capacity at saturation is finite exactly for `s > 1`. -/
lemma summable_boseTerm_one_iff (s : ℝ) : Summable (boseTerm s 1) ↔ 1 < s := by
  have hn (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  change Summable (fun n : ℕ => (1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ s) ↔ _
  simpa [hn] using Real.summable_one_div_nat_add_rpow 1 s

lemma boseTerm_nonneg (s : ℝ) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ boseTerm s z n := by
  unfold boseTerm
  positivity

/-- At or below the critical exponent, the partial capacities grow without bound. -/
lemma tendsto_partialSum_atTop {s : ℝ} (hs : s ≤ 1) :
    Tendsto (fun k => ∑ n ∈ Finset.range k, boseTerm s 1 n) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (boseTerm_nonneg s zero_le_one)).mp
  simpa [summable_boseTerm_one_iff] using not_lt.mpr hs

lemma boseTerm_mono (s : ℝ) (n : ℕ) : MonotoneOn (fun z => boseTerm s z n) (Ici 0) := by
  intro x hx y _ hxy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

lemma summable_boseTerm {s z : ℝ} (hs : 1 < s) (hz : z ∈ Icc 0 1) :
    Summable (boseTerm s z) :=
  .of_nonneg_of_le (boseTerm_nonneg s hz.1)
    (fun n => boseTerm_mono s n hz.1 zero_le_one hz.2) ((summable_boseTerm_one_iff s).2 hs)

/-- Uniform domination by the saturated series gives continuity up to unit fugacity. -/
lemma continuousOn_boseFunction {s : ℝ} (hs : 1 < s) :
    ContinuousOn (boseFunction s) (Icc 0 1) := by
  refine continuousOn_tsum (f := fun n z => boseTerm s z n) ?_
    ((summable_boseTerm_one_iff s).2 hs) ?_
  · intro n
    exact (show Continuous (fun z => boseTerm s z n) by unfold boseTerm; fun_prop).continuousOn
  · intro n z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (boseTerm_nonneg s hz.1 n)]
    exact boseTerm_mono s n hz.1 zero_le_one hz.2

@[simp] lemma boseFunction_zero (s : ℝ) : boseFunction s 0 = 0 := by
  simp [boseFunction, boseTerm]

/-- The excited population strictly increases with fugacity, including at saturation. -/
lemma strictMonoOn_boseFunction {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (boseFunction s) (Icc 0 1) := by
  intro x hx y hy hxy
  apply Summable.tsum_lt_tsum_of_nonneg (i := 0) (boseTerm_nonneg s hx.1)
    (fun n => boseTerm_mono s n hx.1 hy.1 hxy.le) _ (summable_boseTerm hs hy)
  simpa [boseTerm] using hxy

lemma boseFunction_one_pos {s : ℝ} (hs : 1 < s) : 0 < boseFunction s 1 := by
  simpa using strictMonoOn_boseFunction hs (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- At saturation, the coefficient is the value of the Riemann zeta function at `s`. -/
lemma boseFunction_one_eq_riemannZeta {s : ℝ} (hs : 1 < s) :
    (boseFunction s 1 : ℂ) = riemannZeta (s : ℂ) := by
  rw [boseFunction, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa)]
  apply tsum_congr
  intro n
  simp [boseTerm, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ) + 1)]

/-- Every normalized excited population up to capacity is attained at exactly one fugacity. -/
lemma existsUnique_fugacity {s y : ℝ} (hs : 1 < s) (hy : y ∈ Icc 0 (boseFunction s 1)) :
    ∃! z, z ∈ Icc 0 1 ∧ boseFunction s z = y := by
  obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc zero_le_one (continuousOn_boseFunction hs)
    (by simpa using hy)
  refine ⟨z, ⟨hz, hzy⟩, fun w hw => ?_⟩
  exact (strictMonoOn_boseFunction hs).injOn hw.1 hz (hw.2.trans hzy.symm)

/-! ## B. Integrating the continuum density of states -/

open MeasureTheory Real

/-- The `n+1` fugacity term of the continuum number integrand in reduced energy `t`. -/
def spectralTerm (s z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  z ^ (n + 1) * (t ^ (s - 1) * exp (-(((n : ℝ) + 1) * t)))

/-- Integrating each Boltzmann harmonic gives its inverse power of the winding index. -/
lemma integral_spectralTerm {s : ℝ} (hs : 0 < s) (z : ℝ) (n : ℕ) :
    ∫ t in Ioi 0, spectralTerm s z n t = Gamma s * boseTerm s z n := by
  unfold spectralTerm boseTerm
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity), one_div,
    Real.inv_rpow (by positivity)]
  ring

lemma integrableOn_spectralTerm {s : ℝ} (hs : 0 < s) (z : ℝ) (n : ℕ) :
    IntegrableOn (spectralTerm s z n) (Ioi 0) := by
  apply Integrable.const_mul
  simpa only [Real.rpow_one, neg_mul, IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith : -1 < s - 1) zero_lt_one (by positivity : 0 < (n : ℝ) + 1)

/-- The geometric series in fugacity reproduces the continuum occupation integrand. -/
lemma hasSum_spectralTerm (s : ℝ) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : 0 < t) :
    HasSum (fun n => spectralTerm s z n t) (t ^ (s - 1) * (z / (exp t - z))) := by
  have hq0 := mul_nonneg hz.1 (exp_pos (-t)).le
  have hq : z * exp (-t) < 1 := calc
    _ ≤ 1 * exp (-t) := mul_le_mul_of_nonneg_right hz.2 (exp_pos _).le
    _ < 1 := by simpa using exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h := (hasSum_geometric_of_norm_lt_one (by rwa [norm_of_nonneg hq0])).mul_left
    (t ^ (s - 1) * (z * exp (-t)))
  convert h using 1
  · funext n
    have ht' : -(((n : ℝ) + 1) * t) = ((n + 1 : ℕ) : ℝ) * (-t) := by push_cast; ring
    rw [spectralTerm, ht', exp_nat_mul, mul_pow, pow_succ, pow_succ]
    ring
  · have hden : 0 < exp t - z := sub_pos.mpr (hz.2.trans_lt (one_lt_exp_iff.mpr ht))
    rw [exp_neg]
    field_simp [hden.ne']

/-- With dimensionless energy `t`, integrating the Bose occupation against a power-law
density of states yields the Gamma factor times the Bose function, including saturation. -/
lemma integral_boseOccupation {s z : ℝ} (hs : 1 < s) (hz : z ∈ Icc 0 1) :
    ∫ t in Ioi 0, t ^ (s - 1) * (z / (exp t - z)) = Gamma s * boseFunction s z := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hnorm (n : ℕ) : ∫ t in Ioi 0, ‖spectralTerm s z n t‖ = Gamma s * boseTerm s z n := by
    rw [← integral_spectralTerm hs0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [norm_of_nonneg]
    unfold spectralTerm
    exact mul_nonneg (pow_nonneg hz.1 _) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
  calc
    _ = ∫ t in Ioi 0, ∑' n, spectralTerm s z n t := setIntegral_congr_fun measurableSet_Ioi
      fun t ht => (hasSum_spectralTerm s hz ht).tsum_eq.symm
    _ = ∑' n, ∫ t in Ioi 0, spectralTerm s z n t := by
      apply (integral_tsum_of_summable_integral_norm (integrableOn_spectralTerm hs0 z) ?_).symm
      simp_rw [hnorm]
      exact (summable_boseTerm hs hz).mul_left _
    _ = _ := by simp_rw [integral_spectralTerm hs0, tsum_mul_left, boseFunction]

/-- Rescaling energy by a positive thermal energy `θ` gives the full temperature power. -/
lemma integral_boseOccupation_scaled {s z θ : ℝ} (hs : 1 < s) (hz : z ∈ Icc 0 1) (hθ : 0 < θ) :
    ∫ E in Ioi 0, E ^ (s - 1) * (z / (exp (E / θ) - z)) =
      θ ^ s * (Gamma s * boseFunction s z) := by
  calc
    _ = θ * ∫ t in Ioi 0, (t * θ) ^ (s - 1) * (z / (exp ((t * θ) / θ) - z)) := by
      simpa only [zero_mul, smul_eq_mul] using
        (integral_comp_mul_right_Ioi' (fun E => E ^ (s - 1) * (z / (exp (E / θ) - z))) 0 hθ).symm
    _ = θ * (θ ^ (s - 1) * ∫ t in Ioi 0, t ^ (s - 1) * (z / (exp t - z))) := by
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [mul_rpow ht.le hθ.le, mul_div_cancel_right₀ _ hθ.ne']
      ring
    _ = _ := by rw [integral_boseOccupation hs hz, rpow_sub_one hθ.ne']; field_simp

/-! ## C. The critical temperature -/

/-- Excited population at fugacity one in the continuum power-law number equation. -/
def capacity (s A θ : ℝ) : ℝ := (A * boseFunction s 1) * θ ^ s

/-- Reduced temperature at which the excited-state capacity equals the total population. -/
def criticalTemperature (s A N : ℝ) : ℝ := (N / (A * boseFunction s 1)) ^ s⁻¹

/-- Ground population obtained by filling the excited cloud up to its capacity. -/
def condensateNumber (s A N θ : ℝ) : ℝ := max 0 (N - capacity s A θ)

lemma criticalTemperature_pos {s A N : ℝ} (hs : 1 < s) (hA : 0 < A) (hN : 0 < N) :
    0 < criticalTemperature s A N :=
  Real.rpow_pos_of_pos (div_pos hN (mul_pos hA (boseFunction_one_pos hs))) _

/-- At the critical temperature the excited cloud can hold exactly all the atoms. -/
lemma capacity_criticalTemperature {s A N : ℝ} (hs : 1 < s) (hA : 0 < A) (hN : 0 ≤ N) :
    capacity s A (criticalTemperature s A N) = N := by
  have h := mul_pos hA (boseFunction_one_pos hs)
  rw [capacity, criticalTemperature, Real.rpow_inv_rpow (div_nonneg hN h.le) (by linarith)]
  field_simp [hA.ne', (boseFunction_one_pos hs).ne']

/-- For positive atom number, the ground population is positive precisely below threshold. -/
lemma condensateNumber_pos_iff {s A N θ : ℝ} (hs : 1 < s) (hA : 0 < A) (hN : 0 < N)
    (hθ : 0 ≤ θ) : 0 < condensateNumber s A N θ ↔ θ < criticalTemperature s A N := by
  rw [condensateNumber, lt_max_iff, lt_self_iff_false, false_or, sub_pos]
  conv_lhs => rhs; rw [← capacity_criticalTemperature hs hA hN.le]
  simp only [capacity]
  rw [mul_lt_mul_iff_right₀ (mul_pos hA (boseFunction_one_pos hs)),
    Real.rpow_lt_rpow_iff hθ (criticalTemperature_pos hs hA hN).le (by linarith)]

/-- Below the critical temperature the condensate fraction is `1 - (θ / θc)^s`. -/
lemma condensateFraction_below {s A N θ : ℝ} (hs : 1 < s) (hA : 0 < A) (hN : 0 < N)
    (hθ : 0 ≤ θ) (hbelow : θ ≤ criticalTemperature s A N) :
    condensateNumber s A N θ / N = 1 - (θ / criticalTemperature s A N) ^ s := by
  have hc := criticalTemperature_pos hs hA hN
  have hscale := mul_pos hA (boseFunction_one_pos hs)
  have heq := capacity_criticalTemperature hs hA hN.le
  have hcap : capacity s A θ ≤ N := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ hbelow (by linarith)) hscale.le
  rw [condensateNumber, max_eq_right (sub_nonneg.mpr hcap), Real.div_rpow hθ hc.le, capacity]
  have hp := (Real.rpow_pos_of_pos hc s).ne'
  field_simp [hp, hN.ne']
  unfold capacity at heq
  linear_combination -θ ^ s * heq

/-! ## D. Equilibrium with number conservation -/

/-- In the ideal-gas thermodynamic model the ground population and thermal cloud conserve
particle number. A positive ground population pins the fugacity to one. -/
def IsEquilibrium (s A N θ ground z : ℝ) : Prop :=
  0 ≤ ground ∧ z ∈ Icc 0 1 ∧ ground + A * boseFunction s z * θ ^ s = N ∧
    (ground = 0 ∨ z = 1)

/-- Number balance and saturation determine the condensate population throughout both phases. -/
lemma IsEquilibrium.ground_eq {s A N θ ground z : ℝ} (h : IsEquilibrium s A N θ ground z)
    (hs : 1 < s) (hA : 0 ≤ A) (hθ : 0 ≤ θ) : ground = condensateNumber s A N θ := by
  rcases h with ⟨hground, hz, hcount, (rfl | rfl)⟩
  · have hthermal := (strictMonoOn_boseFunction hs).monotoneOn hz
      (right_mem_Icc.mpr zero_le_one) hz.2
    have hcap : N ≤ capacity s A θ := by
      rw [← hcount, zero_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthermal hA) (rpow_nonneg hθ s)
    rw [condensateNumber, max_eq_left (sub_nonpos.mpr hcap)]
  · change ground + capacity s A θ = N at hcount
    rw [condensateNumber, show N - capacity s A θ = ground by linarith, max_eq_right hground]

/-- At positive temperature each total particle number has a unique equilibrium pair
consisting of a ground population and a fugacity. -/
lemma existsUnique_equilibrium {s A N θ : ℝ} (hs : 1 < s) (hA : 0 < A) (hN : 0 ≤ N)
    (hθ : 0 < θ) : ∃! q : ℝ × ℝ, IsEquilibrium s A N θ q.1 q.2 := by
  have hp := rpow_pos_of_pos hθ s
  have hscale := mul_pos hA hp
  have hex : ∃ q : ℝ × ℝ, IsEquilibrium s A N θ q.1 q.2 := by
    by_cases hcap : N ≤ capacity s A θ
    · have hy : N / (A * θ ^ s) ∈ Icc 0 (boseFunction s 1) :=
        ⟨div_nonneg hN hscale.le, (div_le_iff₀ hscale).mpr (by
          simpa only [capacity, mul_assoc, mul_left_comm, mul_comm] using hcap)⟩
      obtain ⟨z, ⟨hz, hzy⟩, _⟩ := existsUnique_fugacity hs hy
      refine ⟨(0, z), le_rfl, hz, ?_, Or.inl rfl⟩
      change 0 + A * boseFunction s z * θ ^ s = N
      rw [zero_add, hzy]
      field_simp
    · refine ⟨(N - capacity s A θ, 1), (sub_pos.mpr (lt_of_not_ge hcap)).le,
        right_mem_Icc.mpr zero_le_one, ?_, Or.inr rfl⟩
      exact sub_add_cancel _ _
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, hq, fun w hw => ?_⟩
  have hg := (hw.ground_eq hs hA.le hθ.le).trans (hq.ground_eq hs hA.le hθ.le).symm
  refine Prod.ext hg ((strictMonoOn_boseFunction hs).injOn hw.2.1 hq.2.1 ?_)
  apply mul_left_cancel₀ hA.ne'
  apply mul_right_cancel₀ hp.ne'
  linarith only [hw.2.2.1, hq.2.2.1, hg]

end ColdAtoms.BoseGas
