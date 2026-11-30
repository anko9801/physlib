/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BCSBEC
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.MonotoneContinuity

/-!

# The continuum BCS–BEC number and gap equations

The gap sets the energy scale on the paired solution curve at fixed positive density.

## i. Overview

We use the zero-temperature, homogeneous, balanced three-dimensional contact mean-field model.
The positive kinetic energy has density of states proportional to its square root. The target
`n` is the physical density divided by the single-spin density-of-states prefactor, and the
target `g` of the subtracted gap integral is proportional to the inverse scattering length.
Both targets use the normalization of `particleIntegral` and `pairingIntegral`.

For a positive gap both integrals converge absolutely. Their integrands fall at least as fast
as `ε^(-3/2)` at large energies. Writing
`η = μ/Δ`, the number equation determines a unique positive scale. Substitution in the gap
equation gives a continuous curve that runs from strong to weak coupling as `η` increases.
For strong coupling we integrate a positive lower bound on `0 < ε ≤ -μ`. For weak coupling
we bound the reduction in the gap integral near the Fermi surface by a logarithm.

## ii. Key results

- `particle_integrableOn` and `pairing_integrableOn` justify the continuum integrals.
- `paired_iff` parameterizes all paired solutions at fixed positive density.
- `paired_unique` and `fixedCoupling_strictAnti` give uniqueness at a prescribed coupling
  and the strict ordering of the solution curve.
- `fixedCoupling_bijective` and `existsUnique_paired` establish that every real coupling
  admits exactly one positive-gap solution at each positive density.

## iii. Table of contents

- A. Absolute convergence
- B. The fixed-density solution curve
- C. Uniqueness and ordering
- D. Continuity of the solution curve
- E. The strong- and weak-coupling endpoints

## iv. References

* M. Marini, F. Pistolesi and G. C. Strinati, *Evolution from BCS superconductivity to Bose
  condensation: analytic results for the crossover in three dimensions*, Eur. Phys. J. B 1,
  151–159 (1998), section II. https://arxiv.org/abs/cond-mat/9703160
-/

@[expose] public noncomputable section

namespace ColdAtoms.BCSBEC

open Set MeasureTheory Real

/-! ## A. Absolute convergence -/

/-- Spin-summed occupation times the continuum density-of-states weight. -/
def particleWeight (μ Δ ε : ℝ) : ℝ := sqrt ε * (2 * occupation ε μ Δ)

/-- Ultraviolet-subtracted pairing integrand with the same density-of-states weight. -/
def pairingWeight (μ Δ ε : ℝ) : ℝ := sqrt ε * ((1 / ε - 1 / excitation ε μ Δ) / 2)

private lemma excitation_cont (μ Δ : ℝ) : Continuous (fun ε => excitation ε μ Δ) := by
  unfold excitation
  fun_prop

private lemma particleWeight_cont (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Continuous (particleWeight μ Δ) := by
  unfold particleWeight occupation
  exact continuous_sqrt.mul (continuous_const.mul
    ((continuous_const.sub ((continuous_id.sub continuous_const).div (excitation_cont μ Δ)
      (fun ε => (excitation_pos ε μ hΔ).ne'))).div_const 2))

private lemma sqrt_div_sq {ε : ℝ} (hε : 0 < ε) : sqrt ε / ε ^ 2 = ε ^ (-3 / 2 : ℝ) := by
  rw [sqrt_eq_rpow, show (-3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, rpow_sub hε, rpow_two]

private lemma excitation_bounds {ε μ Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) :
    |ε - μ| ≤ excitation ε μ Δ ∧ |excitation ε μ Δ - ε| ≤ |μ| + Δ := by
  let E := excitation ε μ Δ
  have hE : 0 < E := excitation_pos ε μ hΔ
  have hs : E ^ 2 = (ε - μ) ^ 2 + Δ ^ 2 := excitation_sq _ _ _
  have hlo : |ε - μ| ≤ E :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg Δ]) hE.le
  have hhi : E ≤ |ε - μ| + Δ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hs, sq_abs (ε - μ), mul_nonneg (abs_nonneg (ε - μ)) hΔ.le]
  refine ⟨hlo, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [le_abs_self (ε - μ), le_abs_self μ]
  · have ht := abs_sub ε μ
    rw [abs_of_nonneg hε] at ht
    linarith

private lemma particle_tail {ε μ Δ : ℝ} (hΔ : 0 < Δ) (hx : 2 * |μ| + 1 < ε) :
    |particleWeight μ Δ ε| ≤ 4 * Δ ^ 2 * ε ^ (-3 / 2 : ℝ) := by
  have he : 0 < ε := by linarith [abs_nonneg μ]
  let E := excitation ε μ Δ
  have hE : 0 < E := excitation_pos ε μ hΔ
  have hξ : ε / 2 ≤ ε - μ := by linarith [le_abs_self μ]
  have hξE : ε - μ ≤ E := (le_abs_self _).trans (excitation_bounds he.le hΔ).1
  have hden : 0 < E * (E + (ε - μ)) := mul_pos hE (by linarith)
  have hr : 2 * occupation ε μ Δ = Δ ^ 2 / (E * (E + (ε - μ))) := by
    change 2 * ((1 - (ε - μ) / E) / 2) = _
    field_simp [hE.ne', (show 0 < E + (ε - μ) by linarith).ne']
    nlinarith only [show E ^ 2 = (ε - μ) ^ 2 + Δ ^ 2 from excitation_sq _ _ _]
  have hbound : ε ^ 2 ≤ 4 * (E * (E + (ε - μ))) := by
    nlinarith only [mul_le_mul (hξ.trans hξE) (show ε / 2 ≤ E + (ε - μ) by linarith)
      (by positivity : 0 ≤ ε / 2) hE.le]
  have hrat : Δ ^ 2 / (E * (E + (ε - μ))) ≤ 4 * Δ ^ 2 / ε ^ 2 := by
    apply (div_le_div_iff₀ hden (sq_pos_of_pos he)).2
    nlinarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg Δ)]
  rw [particleWeight, hr, abs_of_nonneg (by positivity), ← sqrt_div_sq he]
  calc _ ≤ sqrt ε * (4 * Δ ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left hrat (sqrt_nonneg _)
    _ = _ := by ring

private lemma pairing_tail {ε μ Δ : ℝ} (hΔ : 0 < Δ) (hx : 2 * |μ| + 1 < ε) :
    |pairingWeight μ Δ ε| ≤ (|μ| + Δ) * ε ^ (-3 / 2 : ℝ) := by
  have he : 0 < ε := by linarith [abs_nonneg μ]
  let E := excitation ε μ Δ
  have hE : 0 < E := excitation_pos ε μ hΔ
  obtain ⟨hlo, hhi⟩ := excitation_bounds (μ := μ) he.le hΔ
  have hξE : ε - μ ≤ E := (le_abs_self _).trans hlo
  have hbound : ε ^ 2 ≤ 2 * ε * E := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (show ε ≤ 2 * E by linarith [le_abs_self μ]) he.le]
  have heq : (1 / ε - 1 / E) / 2 = (E - ε) / (2 * ε * E) := by field_simp
  have hrat : |E - ε| / (2 * ε * E) ≤ (|μ| + Δ) / ε ^ 2 :=
    (div_le_div_iff₀ (by positivity) (sq_pos_of_pos he)).2
      ((mul_le_mul_of_nonneg_right hhi (sq_nonneg ε)).trans
        (mul_le_mul_of_nonneg_left hbound (by positivity)))
  change |sqrt ε * ((1 / ε - 1 / E) / 2)| ≤ _
  rw [heq, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_div,
    abs_of_pos (by positivity : 0 < 2 * ε * E), ← sqrt_div_sq he]
  calc _ ≤ sqrt ε * ((|μ| + Δ) / ε ^ 2) := mul_le_mul_of_nonneg_left hrat (sqrt_nonneg _)
    _ = _ := by ring

private lemma integrable_tail {f : ℝ → ℝ} {R C : ℝ} (hR : 0 < R)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi R)))
    (hb : ∀ x ∈ Ioi R, |f x| ≤ C * x ^ (-3 / 2 : ℝ)) : IntegrableOn f (Ioi R) := by
  have base := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hR).const_mul C
  refine base.mono' hm ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
  simpa only [Real.norm_eq_abs] using hb x hx

/-- The spin-summed continuum number integral converges for each positive gap. -/
lemma particle_integrableOn (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    IntegrableOn (particleWeight μ Δ) (Ioi 0) := by
  let R := 2 * |μ| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  exact ((particleWeight_cont μ hΔ).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    (integrable_tail hR (particleWeight_cont μ hΔ).aestronglyMeasurable
      fun _ hx => particle_tail hΔ hx)

/-- The renormalized continuum gap integral converges at the origin and at infinity. -/
lemma pairing_integrableOn (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    IntegrableOn (pairingWeight μ Δ) (Ioi 0) := by
  let R := 2 * |μ| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsing : IntegrableOn (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Ioc 0 R) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
    norm_num
  have hreg : Continuous (fun x => sqrt x / excitation x μ Δ) :=
    continuous_sqrt.div (excitation_cont μ Δ) (fun x => (excitation_pos x μ hΔ).ne')
  have hnear := (hsing.sub (hreg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).div_const 2
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  apply IntegrableOn.union
  · refine IntegrableOn.congr_fun hnear (fun x hx => ?_) measurableSet_Ioc
    have hx' : 0 < x := hx.1
    have hp : x ^ (-1 / 2 : ℝ) = sqrt x / x := by
      rw [sqrt_eq_rpow, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub hx', rpow_one]
    simp only [Pi.sub_apply, pairingWeight, hp]
    ring
  · apply integrable_tail hR
    · unfold pairingWeight
      exact (continuous_sqrt.measurable.mul ((measurable_const.div measurable_id).sub
        (measurable_const.div (excitation_cont μ Δ).measurable)
          |>.div_const 2)).aestronglyMeasurable
    · exact fun _ hx => pairing_tail hΔ hx

private lemma integral_positive_energy {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ x ∈ Ioi 0, 0 < f x) : 0 < ∫ x in Ioi (0 : ℝ), f x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => (hp x hx).le)) hi).2
  rw [Set.inter_eq_self_of_subset_right (fun x hx => (hp x hx).ne')]
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Any positive gap gives strictly positive normalized fermion density. -/
lemma particleIntegral_pos (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < particleIntegral μ Δ :=
  integral_positive_energy (particle_integrableOn μ hΔ) fun ε he =>
    mul_pos (Real.sqrt_pos.mpr he) (mul_pos (by norm_num) (occupation_mem_Ioo ε μ hΔ).1)

/-! ## B. The fixed-density solution curve -/

/-- Gap scale which supplies normalized density `n` at fixed ratio `η = μ/Δ`. -/
def fixedGap (n η : ℝ) : ℝ := (n / particleIntegral η 1) ^ ((3 / 2 : ℝ)⁻¹)

/-- Coupling target along the constant-density curve in the normalization of `pairingIntegral`. -/
def fixedCoupling (n η : ℝ) : ℝ := sqrt (fixedGap n η) * pairingIntegral η 1

lemma fixedGap_pos {n : ℝ} (hn : 0 < n) (η : ℝ) : 0 < fixedGap n η :=
  rpow_pos_of_pos (div_pos hn (particleIntegral_pos η zero_lt_one)) _

/-- The number equation selects one positive gap for each chemical-potential to gap ratio. -/
lemma particleIntegral_eq_iff_gap {n Δ : ℝ} (hn : 0 < n) (hΔ : 0 < Δ) (η : ℝ) :
    particleIntegral (η * Δ) Δ = n ↔ Δ = fixedGap n η := by
  have hP := particleIntegral_pos η zero_lt_one
  rw [particleIntegral_rescale η hΔ, fixedGap, Real.eq_rpow_inv hΔ.le (div_pos hn hP).le
    (by norm_num : (3 / 2 : ℝ) ≠ 0), eq_div_iff hP.ne', sqrt_eq_rpow,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hΔ, rpow_one]

/-- Solution of both continuum equations is equivalent to membership in the explicit
fixed-density curve. The parameter is unique, including at `μ = 0`. -/
lemma paired_iff {n μ Δ g : ℝ} (hn : 0 < n) :
    (0 < Δ ∧ particleIntegral μ Δ = n ∧ pairingIntegral μ Δ = g) ↔
      ∃! η, μ = η * Δ ∧ Δ = fixedGap n η ∧ g = fixedCoupling n η := by
  constructor
  · rintro ⟨hΔ, hp, hg⟩
    let η := μ / Δ
    have hμ : μ = η * Δ := (div_mul_cancel₀ μ hΔ.ne').symm
    have hd := (particleIntegral_eq_iff_gap hn hΔ η).1 (hμ ▸ hp)
    refine ⟨η, ⟨hμ, hd, ?_⟩, ?_⟩
    · rw [← hg, hμ, pairingIntegral_rescale η hΔ, fixedCoupling, ← hd]
    · rintro y ⟨hy, _, _⟩
      exact (eq_div_iff hΔ.ne').2 hy.symm
  · rintro ⟨η, ⟨rfl, hd, rfl⟩, _⟩
    have hΔ : 0 < Δ := hd ▸ fixedGap_pos hn η
    refine ⟨hΔ, (particleIntegral_eq_iff_gap hn hΔ η).2 hd, ?_⟩
    rw [pairingIntegral_rescale η hΔ, fixedCoupling, ← hd]

/-! ## C. Uniqueness and ordering -/

private lemma coupled_increment {x y w z A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : A ^ 2 = x ^ 2 + w) (hb : B ^ 2 = y ^ 2 + z) :
    (x - y) * (x / A - y / B) + (z - w) * (1 / A - 1 / B) / 2 =
      ((x - y) ^ 2 * (2 * (A * B - x * y) + w + z) + (z - w) ^ 2) /
        (2 * A * B * (A + B)) := by
  apply (eq_div_iff (by positivity)).2
  calc
    _ = 2 * (x - y) * (x * B ^ 2 - y * A ^ 2 + (x - y) * A * B) +
        (z - w) * (B ^ 2 - A ^ 2) := by
      field_simp
      ring
    _ = _ := by rw [ha, hb]; ring

private lemma weighted_increment_pos {μ₁ μ₂ Δ₁ Δ₂ ε : ℝ} (h₁ : 0 < Δ₁) (h₂ : 0 < Δ₂)
    (he : 0 < ε) (hne : μ₁ ≠ μ₂ ∨ Δ₁ ≠ Δ₂) :
    0 < (μ₂ - μ₁) * (particleWeight μ₂ Δ₂ ε - particleWeight μ₁ Δ₁ ε) +
      (Δ₂ ^ 2 - Δ₁ ^ 2) * (pairingWeight μ₂ Δ₂ ε - pairingWeight μ₁ Δ₁ ε) := by
  let x := ε - μ₁
  let y := ε - μ₂
  let A := excitation ε μ₁ Δ₁
  let B := excitation ε μ₂ Δ₂
  have hA : 0 < A := excitation_pos ε μ₁ h₁
  have hB : 0 < B := excitation_pos ε μ₂ h₂
  have hxy : x * y ≤ A * B := by
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul _ _
      _ ≤ A * B := mul_le_mul (excitation_bounds he.le h₁).1 (excitation_bounds he.le h₂).1
        (abs_nonneg _) hA.le
  have hc : 0 < 2 * (A * B - x * y) + Δ₁ ^ 2 + Δ₂ ^ 2 := by
    linarith [sq_pos_of_pos h₁, sq_nonneg Δ₂]
  have hnum : 0 < (x - y) ^ 2 * (2 * (A * B - x * y) + Δ₁ ^ 2 + Δ₂ ^ 2) +
      (Δ₂ ^ 2 - Δ₁ ^ 2) ^ 2 := by
    rcases hne with hm | hd
    · have h : x - y ≠ 0 := by dsimp [x, y]; intro hz; apply hm; linarith
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h) hc) (sq_nonneg _)
    · have h : Δ₂ ^ 2 ≠ Δ₁ ^ 2 := by
        intro heq
        exact hd (le_antisymm (le_of_sq_le_sq heq.ge h₂.le) (le_of_sq_le_sq heq.le h₁.le))
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hc.le)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have h := div_pos hnum (show 0 < 2 * A * B * (A + B) by positivity)
  rw [← coupled_increment hA hB (excitation_sq ε μ₁ Δ₁) (excitation_sq ε μ₂ Δ₂)] at h
  have heq : (μ₂ - μ₁) * (particleWeight μ₂ Δ₂ ε - particleWeight μ₁ Δ₁ ε) +
      (Δ₂ ^ 2 - Δ₁ ^ 2) * (pairingWeight μ₂ Δ₂ ε - pairingWeight μ₁ Δ₁ ε) =
      sqrt ε * ((x - y) * (x / A - y / B) + (Δ₂ ^ 2 - Δ₁ ^ 2) * (1 / A - 1 / B) / 2) := by
    simp only [particleWeight, pairingWeight, occupation, x, y, A, B]
    ring
  exact heq ▸ mul_pos (sqrt_pos.mpr he) h

/-- The weighted change in the two equations is strictly positive between distinct paired
states. This finite-difference estimate uses the cancellation of the mixed responses. -/
lemma paired_increment_pos {μ₁ μ₂ Δ₁ Δ₂ : ℝ} (h₁ : 0 < Δ₁) (h₂ : 0 < Δ₂)
    (hne : μ₁ ≠ μ₂ ∨ Δ₁ ≠ Δ₂) :
    0 < (μ₂ - μ₁) * (particleIntegral μ₂ Δ₂ - particleIntegral μ₁ Δ₁) +
      (Δ₂ ^ 2 - Δ₁ ^ 2) * (pairingIntegral μ₂ Δ₂ - pairingIntegral μ₁ Δ₁) := by
  have hp₁ := particle_integrableOn μ₁ h₁
  have hp₂ := particle_integrableOn μ₂ h₂
  have hg₁ := pairing_integrableOn μ₁ h₁
  have hg₂ := pairing_integrableOn μ₂ h₂
  have hn := (hp₂.sub hp₁).const_mul (μ₂ - μ₁)
  have hg := (hg₂.sub hg₁).const_mul (Δ₂ ^ 2 - Δ₁ ^ 2)
  have hi := integral_positive_energy (hn.add hg) fun _ he => weighted_increment_pos h₁ h₂ he hne
  change 0 < ∫ ε in Ioi (0 : ℝ), (μ₂ - μ₁) * (particleWeight μ₂ Δ₂ ε - particleWeight μ₁ Δ₁ ε) +
    (Δ₂ ^ 2 - Δ₁ ^ 2) * (pairingWeight μ₂ Δ₂ ε - pairingWeight μ₁ Δ₁ ε) at hi
  rw [integral_add (f := fun ε => (μ₂ - μ₁) * (particleWeight μ₂ Δ₂ ε - particleWeight μ₁ Δ₁ ε))
    (g := fun ε => (Δ₂ ^ 2 - Δ₁ ^ 2) * (pairingWeight μ₂ Δ₂ ε - pairingWeight μ₁ Δ₁ ε)) hn hg,
    integral_const_mul, integral_const_mul, integral_sub hp₂ hp₁,
    integral_sub hg₂ hg₁] at hi
  exact hi

/-- Equal particle density and equal renormalized coupling determine at most one paired state. -/
lemma paired_unique {μ₁ μ₂ Δ₁ Δ₂ : ℝ} (h₁ : 0 < Δ₁) (h₂ : 0 < Δ₂)
    (hn : particleIntegral μ₁ Δ₁ = particleIntegral μ₂ Δ₂)
    (hg : pairingIntegral μ₁ Δ₁ = pairingIntegral μ₂ Δ₂) : μ₁ = μ₂ ∧ Δ₁ = Δ₂ := by
  by_contra! h
  have hne : μ₁ ≠ μ₂ ∨ Δ₁ ≠ Δ₂ := by tauto
  simpa only [hn, hg, sub_self, mul_zero, add_zero, lt_self_iff_false] using
    paired_increment_pos h₁ h₂ hne

private lemma particleIntegral_unit_strictMono : StrictMono (fun η => particleIntegral η 1) := by
  intro a b hab
  have h := paired_increment_pos (Δ₁ := 1) (Δ₂ := 1) zero_lt_one zero_lt_one (Or.inl hab.ne)
  simp only [sub_self, zero_mul, add_zero] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hab)).mp h)

/-- At fixed particle density, increasing `μ/Δ` strictly lowers the pairing gap. -/
lemma fixedGap_strictAnti {n : ℝ} (hn : 0 < n) : StrictAnti (fixedGap n) := by
  intro a b hab
  apply rpow_lt_rpow (div_pos hn (particleIntegral_pos b zero_lt_one)).le
  · exact div_lt_div_of_pos_left hn (particleIntegral_pos a zero_lt_one)
      (particleIntegral_unit_strictMono hab)
  · norm_num

/-- At fixed density the normalized inverse scattering length strictly decreases along
the solution curve as the chemical-potential to gap ratio increases. -/
lemma fixedCoupling_strictAnti {n : ℝ} (hn : 0 < n) : StrictAnti (fixedCoupling n) := by
  intro a b hab
  have ha := fixedGap_pos hn a
  have hb := fixedGap_pos hn b
  have hd := fixedGap_strictAnti hn hab
  have h := paired_increment_pos (μ₁ := a * fixedGap n a) (μ₂ := b * fixedGap n b)
    ha hb (Or.inr hd.ne')
  rw [(particleIntegral_eq_iff_gap hn ha a).2 rfl, (particleIntegral_eq_iff_gap hn hb b).2 rfl,
    sub_self, mul_zero, zero_add, pairingIntegral_rescale _ ha, pairingIntegral_rescale _ hb] at h
  have hw : fixedGap n b ^ 2 - fixedGap n a ^ 2 < 0 := sub_neg.mpr ((sq_lt_sq₀ hb.le ha.le).2 hd)
  exact sub_neg.mp (neg_of_mul_pos_right h hw.le)

/-! ## D. Continuity of the solution curve -/

private lemma continuousAt_integral_parameter {f : ℝ → ℝ → ℝ} {a : ℝ} {bound : ℝ → ℝ}
    (hi : ∀ b, IntegrableOn (f b) (Ioi 0)) (hb : IntegrableOn bound (Ioi 0))
    (hd : ∀ᶠ b in nhds a, ∀ x ∈ Ioi 0, |f b x| ≤ bound x)
    (hc : ∀ x ∈ Ioi 0, ContinuousAt (fun b => f b x) a) :
    ContinuousAt (fun b => ∫ x in Ioi (0 : ℝ), f b x) a := by
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Filter.Eventually.of_forall fun b => (hi b).aestronglyMeasurable
  · filter_upwards [hd] with b h
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => by
      simpa only [Real.norm_eq_abs] using h x hx)
  · exact hb
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => (hc x hx).tendsto)

private lemma particleIntegral_unit_continuous : Continuous (fun η => particleIntegral η 1) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_integral_parameter (f := fun b => particleWeight b 1)
    (fun b => particle_integrableOn b zero_lt_one) (particle_integrableOn (a + 1) zero_lt_one)
  · filter_upwards [gt_mem_nhds (show a < a + 1 by linarith)] with b hb
    intro x hx
    have hm : StrictMono (fun t => occupation x t 1) := by
      apply strictMono_of_deriv_pos
      intro t
      rw [(hasDerivAt_occupation x t zero_lt_one).deriv]
      have := excitation_pos x t zero_lt_one
      positivity
    have hp := (occupation_mem_Ioo x b zero_lt_one).1
    rw [particleWeight, abs_of_nonneg (by positivity), particleWeight]
    exact mul_le_mul_of_nonneg_left (by linarith [hm hb]) (sqrt_nonneg _)
  · intro x _
    exact continuousAt_const.mul (continuousAt_const.mul
      (hasDerivAt_occupation x a zero_lt_one).continuousAt)

private lemma pairingIntegral_unit_continuous : Continuous (fun η => pairingIntegral η 1) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let R := 2 * (|a| + 1) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let bound := fun x : ℝ => if x ≤ R then (x ^ (-1 / 2 : ℝ) + sqrt x) / 2
    else (|a| + 2) * x ^ (-3 / 2 : ℝ)
  have hb : IntegrableOn bound (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    apply IntegrableOn.union
    · have hs : IntegrableOn (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Ioc 0 R) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
        norm_num
      have hi := (hs.add (continuous_sqrt.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)).div_const 2
      exact IntegrableOn.congr_fun hi (fun x hx => by simp [bound, hx.2]) measurableSet_Ioc
    · have hi := (integrableOn_Ioi_rpow_of_lt
        (by norm_num : (-3 / 2 : ℝ) < -1) hR).const_mul (|a| + 2)
      exact IntegrableOn.congr_fun hi (fun x hx => by simp [bound, not_le.mpr hx]) measurableSet_Ioi
  apply continuousAt_integral_parameter (f := fun b => pairingWeight b 1)
    (fun b => pairing_integrableOn b zero_lt_one) hb
  · filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb'
    have hd : |b - a| < 1 := by simpa [Real.dist_eq] using hb'
    have hba : |b| ≤ |a| + 1 := by
      calc |b| = |(b - a) + a| := by rw [sub_add_cancel]
        _ ≤ |b - a| + |a| := abs_add_le _ _
        _ ≤ _ := by linarith
    intro x hx
    have hx' : 0 < x := hx
    by_cases hxr : x ≤ R
    · simp only [bound, hxr, ↓reduceIte, pairingWeight, abs_mul, abs_of_nonneg (sqrt_nonneg _),
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hE : 1 ≤ excitation x b 1 := by
        apply le_of_sq_le_sq _ (excitation_pos x b zero_lt_one).le
        rw [excitation_sq]
        linarith [sq_nonneg (x - b)]
      have h := abs_sub (1 / x) (1 / excitation x b 1)
      rw [abs_of_pos (one_div_pos.mpr hx'),
        abs_of_pos (one_div_pos.mpr (excitation_pos x b zero_lt_one))] at h
      have hg : |1 / x - 1 / excitation x b 1| ≤ 1 / x + 1 :=
        h.trans (add_le_add le_rfl ((div_le_one (excitation_pos x b zero_lt_one)).2 hE))
      have hr : sqrt x / x = x ^ (-1 / 2 : ℝ) := by
        rw [sqrt_eq_rpow, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub hx', rpow_one]
      rw [← hr]
      have hmul := mul_le_mul_of_nonneg_left hg (sqrt_nonneg x)
      simp only [mul_add, mul_one, mul_one_div] at hmul
      linarith
    · simp only [bound, hxr, ↓reduceIte]
      have hh : 2 * |b| + 1 < x := lt_of_le_of_lt (by dsimp [R]; linarith) (lt_of_not_ge hxr)
      exact (pairing_tail zero_lt_one hh).trans
        (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hx'.le _))
  · intro x _
    have hE : Continuous (fun b => excitation x b 1) := by unfold excitation; fun_prop
    exact continuousAt_const.mul ((continuousAt_const.sub
      (continuousAt_const.div hE.continuousAt (excitation_pos x a zero_lt_one).ne')).div_const 2)

/-- At fixed number density the gap varies continuously with the ratio `μ/Δ`. -/
lemma fixedGap_continuous (n : ℝ) : Continuous (fixedGap n) := by
  unfold fixedGap
  exact (continuous_const.div particleIntegral_unit_continuous
    (fun x => (particleIntegral_pos x zero_lt_one).ne')).rpow_const
      (fun _ => Or.inr (by norm_num))

/-- The normalized scattering parameter changes continuously with `μ/Δ`. -/
lemma fixedCoupling_continuous (n : ℝ) : Continuous (fixedCoupling n) :=
  (continuous_sqrt.comp (fixedGap_continuous n)).mul pairingIntegral_unit_continuous

/-! ## E. The strong- and weak-coupling endpoints -/

private lemma nonneg_ae_energy {f : ℝ → ℝ} (h : ∀ x, 0 < x → 0 ≤ f x) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
  (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => h x hx)

private lemma particleWeight_nonneg (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    0 ≤ particleWeight μ Δ x := by
  have := (occupation_mem_Ioo x μ hΔ).1
  unfold particleWeight
  positivity

private lemma strong_gap_bound {T : ℝ} (hT : 0 < T) :
    sqrt T / 4 ≤ pairingIntegral (-T) 1 := by
  have hE (x : ℝ) (hx : 0 < x) : x + T ≤ excitation x (-T) 1 := by
    simpa only [sub_neg_eq_add, abs_of_pos (add_pos hx hT)] using
      (excitation_bounds (μ := -T) hx.le zero_lt_one).1
  have hpos (x : ℝ) (hx : 0 < x) : 0 ≤ pairingWeight (-T) 1 x := by
    unfold pairingWeight
    have : 1 / excitation x (-T) 1 ≤ 1 / x :=
      one_div_le_one_div_of_le hx (by linarith [hE x hx])
    positivity
  have hi := pairing_integrableOn (-T) zero_lt_one
  have hs : Ioc 0 T ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
  have hsub := setIntegral_mono_set hi (nonneg_ae_energy hpos) (Filter.Eventually.of_forall hs)
  have hc : IntegrableOn (fun _ : ℝ => 1 / (4 * sqrt T)) (Ioc 0 T) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpart := setIntegral_mono_on hc (hi.mono_set hs) measurableSet_Ioc (fun x hx => by
    have hx0 := hx.1
    have hxT := hx.2
    have he : 2 * x ≤ excitation x (-T) 1 := by linarith [hE x hx0]
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < 2 * x) he
    have hdiff : 1 / (2 * x) ≤ 1 / x - 1 / excitation x (-T) 1 := by
      have h : 1 / x = 2 * (1 / (2 * x)) := by field_simp
      linarith
    have hrt := sqrt_pos.mpr hx0
    have hrT := sqrt_pos.mpr hT
    have hlo := one_div_le_one_div_of_le (by positivity : 0 < 4 * sqrt x)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxT) (by norm_num : (0 : ℝ) ≤ 4))
    apply hlo.trans
    unfold pairingWeight
    calc
      _ = sqrt x * ((1 / (2 * x)) / 2) := by
        field_simp
        nlinarith [sq_sqrt hx0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hrt.le)
  have hval : (∫ _ : ℝ in Ioc 0 T, 1 / (4 * sqrt T)) = sqrt T / 4 := by
    rw [setIntegral_const, Measure.real, volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    simp only [sub_zero, smul_eq_mul]
    field_simp [(sqrt_pos.mpr hT).ne']
    nlinarith [sq_sqrt hT.le]
  exact hval ▸ hpart.trans hsub

private lemma raw_coupling {n Δ : ℝ} (hn : 0 < n) (hΔ : 0 < Δ) (η : ℝ) :
    fixedCoupling n η = (n / particleIntegral (η * Δ) Δ) ^ (1 / 3 : ℝ) *
      pairingIntegral (η * Δ) Δ := by
  have hP := particleIntegral_pos η zero_lt_one
  rw [fixedCoupling, fixedGap, sqrt_eq_rpow, ← rpow_mul (div_pos hn hP).le,
    show (3 / 2 : ℝ)⁻¹ * (1 / 2) = 1 / 3 by norm_num, particleIntegral_rescale η hΔ,
    pairingIntegral_rescale η hΔ, show n / (Δ * sqrt Δ * particleIntegral η 1) =
      (n / particleIntegral η 1) / (Δ * sqrt Δ) by ring,
    div_rpow (div_pos hn hP).le (by positivity)]
  have hscale : (Δ * sqrt Δ) ^ (1 / 3 : ℝ) = sqrt Δ := by
    rw [sqrt_eq_rpow, mul_comm Δ, ← rpow_add_one hΔ.ne', ← rpow_mul hΔ.le]
    norm_num
  rw [hscale]
  field_simp [(sqrt_pos.mpr hΔ).ne']

private lemma weak_number_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    particleIntegral 1 t ≤ 2 + particleIntegral 1 1 := by
  have hi := particle_integrableOn 1 ht
  have hi1 := particle_integrableOn 1 zero_lt_one
  have hs : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h
  have hc : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs0 : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have hnear := setIntegral_mono_on (hi.mono_set hs0) hc measurableSet_Ioc
    (fun x hx => by
      have ho := (occupation_mem_Ioo x 1 ht).2.le
      have he : sqrt x ≤ 1 := by simpa using sqrt_le_sqrt hx.2
      exact (mul_le_mul_of_nonneg_left (by linarith : 2 * occupation x 1 t ≤ 2)
        (sqrt_nonneg _)).trans (by linarith))
  have hfar := setIntegral_mono_on (hi.mono_set hs) (hi1.mono_set hs) measurableSet_Ioi
    (fun x hx => by
      have htE : excitation x 1 t ≤ excitation x 1 1 := by
        apply le_of_sq_le_sq _ (excitation_pos x 1 zero_lt_one).le
        rw [excitation_sq, excitation_sq]
        nlinarith [sq_le_sq₀ ht.le zero_le_one |>.2 ht1]
      have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)
        (excitation_pos x 1 ht) htE
      unfold particleWeight occupation
      exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _))
  have hsub := setIntegral_mono_set hi1
    (nonneg_ae_energy (fun x _ => particleWeight_nonneg _ zero_lt_one x))
    (Filter.Eventually.of_forall hs)
  change (∫ x in Ioi (0 : ℝ), particleWeight 1 t x) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set hs0) (hi.mono_set hs)]
  simp [Measure.real, volume_Ioc] at hnear
  exact add_le_add hnear (hfar.trans hsub)

private lemma weak_gap_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    -log t / 4 - (1 - t) / 2 ≤ pairingIntegral 1 1 - pairingIntegral 1 t := by
  let d := fun x => pairingWeight 1 1 x - pairingWeight 1 t x
  have hd (x : ℝ) : d x = sqrt x * (1 / excitation x 1 t - 1 / excitation x 1 1) / 2 := by
    dsimp [d, pairingWeight]
    ring
  have hdiff (x : ℝ) : 0 ≤ 1 / excitation x 1 t - 1 / excitation x 1 1 := by
    apply sub_nonneg.mpr (one_div_le_one_div_of_le (excitation_pos x 1 ht) _)
    apply le_of_sq_le_sq _ (excitation_pos x 1 zero_lt_one).le
    rw [excitation_sq, excitation_sq]
    linarith [(sq_le_sq₀ ht.le zero_le_one).2 ht1]
  have hi : IntegrableOn d (Ioi 0) :=
    (pairing_integrableOn 1 zero_lt_one).sub (pairing_integrableOn 1 ht)
  have hs : Ioc (1 + t) 2 ⊆ Ioi (0 : ℝ) := fun _ h => by
    have := h.1
    exact mem_Ioi.mpr (by linarith)
  have hsub := setIntegral_mono_set hi (nonneg_ae_energy (fun x _ => by
    rw [hd]
    have := hdiff x
    positivity)) (Filter.Eventually.of_forall hs)
  let f := fun x : ℝ => (1 / (x - 1)) / 4 - 1 / 2
  have hab : 1 + t ≤ 2 := by linarith
  have hc : ContinuousOn (fun x : ℝ => 1 / (x - 1)) (Icc (1 + t) 2) :=
    continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun _ hx => by have := hx.1; dsimp; linarith)
  have hf : IntegrableOn f (Ioc (1 + t) 2) :=
    ((hc.div_const 4).sub continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpart := setIntegral_mono_on hf (hi.mono_set hs) measurableSet_Ioc (fun x hx => by
    have hx0 : t < x - 1 := by linarith [hx.1]
    have hx1 : 0 < x - 1 := ht.trans hx0
    have hE : excitation x 1 t ≤ 2 * (x - 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [excitation_sq]
      nlinarith [(sq_le_sq₀ ht.le hx1.le).2 hx0.le, sq_nonneg (x - 1)]
    have hE1 : 1 ≤ excitation x 1 1 := by
      apply le_of_sq_le_sq _ (excitation_pos x 1 zero_lt_one).le
      rw [excitation_sq]
      linarith [sq_nonneg (x - 1)]
    have h1 := one_div_le_one_div_of_le (excitation_pos x 1 ht) hE
    have h2 := (div_le_one (excitation_pos x 1 zero_lt_one)).2 hE1
    have h3 : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt (by linarith : 1 ≤ x)
    have h4 := mul_le_mul_of_nonneg_right h3 (hdiff x)
    rw [hd]
    dsimp [f]
    rw [show 1 / (2 * (x - 1)) = 1 / (x - 1) / 2 by field_simp] at h1
    linarith)
  have hval : (∫ x in Ioc (1 + t) 2, f x) = -log t / 4 - (1 - t) / 2 := by
    rw [← intervalIntegral.integral_of_le hab]
    have hi' := hc.intervalIntegrable_of_Icc (μ := volume) hab
    dsimp [f]
    rw [intervalIntegral.integral_sub (hi'.div_const 4) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
        (fun x : ℝ => 1 / x) 1, add_sub_cancel_left, show (2 : ℝ) - 1 = 1 by norm_num,
      integral_one_div_of_pos ht zero_lt_one, Real.log_div one_ne_zero ht.ne',
      Real.log_one, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  change _ ≤ (∫ x in Ioi (0 : ℝ), pairingWeight 1 1 x) - ∫ x in Ioi (0 : ℝ), pairingWeight 1 t x
  rw [← integral_sub (pairing_integrableOn 1 zero_lt_one) (pairing_integrableOn 1 ht), ← hval]
  exact hpart.trans hsub

private lemma exists_coupling_gt {n : ℝ} (hn : 0 < n) (g : ℝ) :
    ∃ η, g < fixedCoupling n η := by
  let c := sqrt (fixedGap n 0)
  have hc : 0 < c := sqrt_pos.mpr (fixedGap_pos hn 0)
  let r := 4 * (|g| + 1) / c
  have hr : 0 < r := by dsimp [r]; positivity
  have hT := sq_pos_of_pos hr
  have hb := strong_gap_bound hT
  rw [sqrt_sq hr.le] at hb
  have hfac : c ≤ sqrt (fixedGap n (-(r ^ 2))) :=
    sqrt_le_sqrt ((fixedGap_strictAnti hn).antitone (by linarith))
  refine ⟨-(r ^ 2), ?_⟩
  calc
    g < |g| + 1 := by linarith [le_abs_self g]
    _ = c * (r / 4) := by dsimp [r]; field_simp
    _ ≤ _ := mul_le_mul hfac hb (by positivity) (sqrt_nonneg _)

private lemma exists_coupling_lt {n : ℝ} (hn : 0 < n) (g : ℝ) :
    ∃ η, fixedCoupling n η < g := by
  let c := (n / (2 + particleIntegral 1 1)) ^ (1 / 3 : ℝ)
  have hP := particleIntegral_pos 1 zero_lt_one
  have hc : 0 < c := rpow_pos_of_pos (div_pos hn (by positivity)) _
  let q := -(|g| + 1) / c
  have hq : q < 0 := div_neg_of_neg_of_pos (by linarith [abs_nonneg g]) hc
  let K := |pairingIntegral 1 1| + |q| + 2
  have hK : 0 < K := by dsimp [K]; positivity
  let t := exp (-4 * K)
  have ht : 0 < t := exp_pos _
  have ht1 : t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hg := weak_gap_bound ht ht1
  rw [show log t = -4 * K from log_exp _] at hg
  have hgq : pairingIntegral 1 t < q := by
    dsimp [K] at hg
    linarith [le_abs_self (pairingIntegral 1 1), neg_abs_le q]
  have hfac : c ≤ (n / particleIntegral 1 t) ^ (1 / 3 : ℝ) :=
    rpow_le_rpow (div_pos hn (by positivity)).le (div_le_div_of_nonneg_left hn.le
      (particleIntegral_pos 1 ht) (weak_number_bound ht ht1)) (by norm_num)
  refine ⟨1 / t, ?_⟩
  rw [raw_coupling hn ht (1 / t), div_mul_cancel₀ 1 ht.ne']
  calc
    _ ≤ c * pairingIntegral 1 t := mul_le_mul_of_nonpos_right hfac (hgq.trans hq).le
    _ < c * q := mul_lt_mul_of_pos_left hgq hc
    _ = -(|g| + 1) := by dsimp [q]; field_simp
    _ < g := by linarith [neg_abs_le g]

/-- At every positive density the paired curve takes every real value of the
renormalized inverse scattering length exactly once. -/
lemma fixedCoupling_bijective {n : ℝ} (hn : 0 < n) : Function.Bijective (fixedCoupling n) := by
  refine ⟨(fixedCoupling_strictAnti hn).injective, fun g => ?_⟩
  obtain ⟨a, ha⟩ := exists_coupling_gt hn g
  obtain ⟨b, hb⟩ := exists_coupling_lt hn g
  have hab : a ≤ b := le_of_not_gt fun h => (hb.trans ha).asymm (fixedCoupling_strictAnti hn h)
  obtain ⟨η, _, hη⟩ := intermediate_value_Icc' hab (fixedCoupling_continuous n).continuousOn
    (show g ∈ Icc (fixedCoupling n b) (fixedCoupling n a) from ⟨hb.le, ha.le⟩)
  exact ⟨η, hη⟩

/-- The fixed-density inverse scattering length diverges to `+∞` on the molecular side. -/
lemma fixedCoupling_tendsto_atBot {n : ℝ} (hn : 0 < n) :
    Filter.Tendsto (fixedCoupling n) Filter.atBot Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro g
  obtain ⟨a, ha⟩ := exists_coupling_gt hn g
  filter_upwards [Filter.eventually_le_atBot a] with η hη
  exact ha.le.trans ((fixedCoupling_strictAnti hn).antitone hη)

/-- The fixed-density inverse scattering length diverges to `-∞` on the BCS side. -/
lemma fixedCoupling_tendsto_atTop {n : ℝ} (hn : 0 < n) :
    Filter.Tendsto (fixedCoupling n) Filter.atTop Filter.atBot := by
  apply Filter.tendsto_atBot.mpr
  intro g
  obtain ⟨a, ha⟩ := exists_coupling_lt hn g
  filter_upwards [Filter.eventually_ge_atTop a] with η hη
  exact ((fixedCoupling_strictAnti hn).antitone hη).trans ha.le

/-- For every positive density and every real coupling, the continuum mean-field
number and gap equations have exactly one paired solution `(μ, Δ)`. -/
lemma existsUnique_paired {n : ℝ} (hn : 0 < n) (g : ℝ) :
    ∃! p : ℝ × ℝ, 0 < p.2 ∧ particleIntegral p.1 p.2 = n ∧ pairingIntegral p.1 p.2 = g := by
  obtain ⟨η, hη⟩ := (fixedCoupling_bijective hn).surjective g
  have hd := fixedGap_pos hn η
  have hp := (particleIntegral_eq_iff_gap hn hd η).2 rfl
  have hg : pairingIntegral (η * fixedGap n η) (fixedGap n η) = g :=
    (pairingIntegral_rescale η hd).trans hη
  refine ⟨⟨η * fixedGap n η, fixedGap n η⟩, ⟨hd, hp, hg⟩, ?_⟩
  rintro ⟨μ, Δ⟩ ⟨hd', hp', hg'⟩
  obtain ⟨rfl, rfl⟩ := paired_unique hd' hd (hp'.trans hp.symm) (hg'.trans hg.symm)
  rfl

/-- The fixed-density scattering parameter is an order-reversing homeomorphism
of the ratio `μ/Δ`. Its inverse is the continuous ratio as a function of coupling. -/
def ratioToCoupling {n : ℝ} (hn : 0 < n) : ℝ ≃ₜ ℝᵒᵈ :=
  (OrderIso.ofBijective (β := ℝᵒᵈ) (fixedCoupling n) (fixedCoupling_bijective hn)
    (fun _ _ => (fixedCoupling_strictAnti hn).le_iff_ge)).toHomeomorph

/-- The chemical potential and positive gap vary continuously along the unique
paired crossover curve at fixed density. -/
lemma exists_continuous_paired {n : ℝ} (hn : 0 < n) :
    ∃ f : ℝ → ℝ × ℝ, Continuous f ∧
      ∀ g, 0 < (f g).2 ∧ particleIntegral (f g).1 (f g).2 = n ∧
        pairingIntegral (f g).1 (f g).2 = g := by
  let η : ℝ → ℝ := (ratioToCoupling hn).symm
  have hη : Continuous η := (ratioToCoupling hn).symm.continuous
  have hgap : Continuous (fun g => fixedGap n (η g)) := (fixedGap_continuous n).comp hη
  refine ⟨fun g => (η g * fixedGap n (η g), fixedGap n (η g)), (hη.mul hgap).prodMk hgap, ?_⟩
  intro g
  have hpos := fixedGap_pos hn (η g)
  refine ⟨hpos, (particleIntegral_eq_iff_gap hn hpos (η g)).2 rfl, ?_⟩
  rw [pairingIntegral_rescale _ hpos]
  exact (ratioToCoupling hn).apply_symm_apply g

end ColdAtoms.BCSBEC
