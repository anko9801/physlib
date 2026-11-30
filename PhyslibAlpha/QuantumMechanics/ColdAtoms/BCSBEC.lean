/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasiparticles across the BCS–BEC crossover

The excitation minimum of a paired Fermi gas changes at zero chemical potential.

## i. Overview

We use the zero-temperature uniform, spin-balanced contact mean-field model. A gauge
choice makes the nonzero gap real and positive. The two-dimensional Nambu block has
diagonal entries `±(ε - μ)`, where `ε ≥ 0` is the free kinetic energy, and off-diagonal
entries equal to the gap. The spectral minimum occurs at positive kinetic energy for
`μ > 0` and at zero kinetic energy for `μ ≤ 0`. For quadratic dispersion in the
continuum the former minimum is attained on a sphere of momenta.

The renormalized gap equation integrates `1/(2ε) - 1/(2E)` against the measure of
positive kinetic energies. Its sign is fixed for `μ ≤ 0`. Thus any paired solution
satisfying the gap equation with nonpositive inverse scattering length, including
unitarity, lies on the `μ > 0` side of the change in the excitation minimum.

## ii. Key results

- `mem_spectrum_nambuMatrix_iff` identifies the two quasiparticle eigenvalues.
- `coherenceFactors` constructs the normalized positive-energy eigenvector.
- `excitation_min_iff` locates the minimum, including the case `μ = 0`.
- `numberDensity_injective` gives uniqueness of the chemical potential at fixed gap and density.
- `chemicalPotential_pos_of_nonpositive_invScatteringLength` gives the restriction
  on any solution of the renormalized gap equation.
- `particleIntegral_rescale` and `pairingIntegral_rescale` reduce the three-dimensional
  radial integrals to the single ratio `μ / Δ`.

## iii. Table of contents

- A. The mean-field spectrum and coherence factors
- B. Crossover in the excitation minimum
- C. The number equation at fixed gap
- D. The sign of the renormalized gap equation
- E. Scaling the continuum number and gap equations

## iv. References

- J. R. Engelbrecht, M. Randeria and C. A. R. Sá de Melo, *BCS to Bose crossover:
  Broken-symmetry state*, Phys. Rev. B 55, 15153 (1997),
  https://doi.org/10.1103/PhysRevB.55.15153.
-/

@[expose] public noncomputable section

namespace ColdAtoms.BCSBEC

open Set MeasureTheory

/-!
## A. The mean-field spectrum and coherence factors
-/

/-- The real Nambu block in a gauge in which the pairing gap is real. -/
def nambuMatrix (ξ Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ξ, Δ; Δ, -ξ]

/-- Quasiparticle energy for kinetic energy `ε`, chemical potential `μ` and gap `Δ`. -/
def excitation (ε μ Δ : ℝ) : ℝ := Real.sqrt ((ε - μ) ^ 2 + Δ ^ 2)

lemma excitation_sq (ε μ Δ : ℝ) : excitation ε μ Δ ^ 2 = (ε - μ) ^ 2 + Δ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma excitation_pos (ε μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < excitation ε μ Δ := by
  unfold excitation
  positivity

/-- The two real eigenvalues of the Nambu block are the particle and hole branches. -/
lemma mem_spectrum_nambuMatrix_iff (ε μ Δ E : ℝ) :
    E ∈ spectrum ℝ (nambuMatrix (ε - μ) Δ) ↔
      E = excitation ε μ Δ ∨ E = -excitation ε μ Δ := by
  have hd : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nambuMatrix (ε - μ) Δ).det =
      E ^ 2 - ((ε - μ) ^ 2 + Δ ^ 2) := by
    simp [Matrix.det_fin_two, nambuMatrix]
    ring
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, hd, sub_eq_zero, ← excitation_sq]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- The particle occupation per spin in the paired ground state. It equals the squared
hole component of the positive-energy Nambu eigenvector. -/
def occupation (ε μ Δ : ℝ) : ℝ := (1 - (ε - μ) / excitation ε μ Δ) / 2

/-- At nonzero gap both coherence weights are strictly between zero and one. -/
lemma occupation_mem_Ioo (ε μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    occupation ε μ Δ ∈ Ioo 0 1 := by
  let E := excitation ε μ Δ
  have hE := excitation_pos ε μ hΔ
  have hsq := excitation_sq ε μ Δ
  have hp : 0 < Δ ^ 2 := by positivity
  have hlt : |ε - μ| < E := by
    apply (sq_lt_sq₀ (abs_nonneg _) hE.le).mp
    rw [sq_abs]
    exact hsq ▸ lt_add_of_pos_right _ hp
  have hratio := (abs_lt.mp hlt)
  have h₁ : -1 < (ε - μ) / E := (lt_div_iff₀ hE).2 (by linarith [hratio.1])
  have h₂ : (ε - μ) / E < 1 := (div_lt_iff₀ hE).2 (by linarith [hratio.2])
  change (1 - (ε - μ) / E) / 2 ∈ Ioo 0 1
  exact ⟨by linarith, by linarith⟩

/-- The coherence amplitudes are the nonnegative components of the normalized Nambu
eigenvector of energy `E`. Its hole component squared is the occupation per spin. -/
lemma coherenceFactors (ε μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = 1 ∧ v ^ 2 = occupation ε μ Δ ∧
      Matrix.mulVec (nambuMatrix (ε - μ) Δ) ![u, v] = excitation ε μ Δ • ![u, v] := by
  let E := excitation ε μ Δ
  let ξ := ε - μ
  have hE : 0 < E := excitation_pos ε μ hΔ
  have hEsq : E ^ 2 = ξ ^ 2 + Δ ^ 2 := excitation_sq ε μ Δ
  have hξ : |ξ| < E := by
    apply (sq_lt_sq₀ (abs_nonneg _) hE.le).mp
    rw [sq_abs, hEsq]
    exact lt_add_of_pos_right _ (by positivity)
  have hplus : 0 < E + ξ := by linarith [(abs_lt.mp hξ).1]
  let D := Real.sqrt (2 * E * (E + ξ))
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hDsq : D ^ 2 = 2 * E * (E + ξ) := Real.sq_sqrt (by positivity)
  refine ⟨(E + ξ) / D, Δ / D, div_pos hplus hD, div_pos hΔ hD, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div]
    apply (div_eq_iff (pow_ne_zero _ hD.ne')).2
    rw [hDsq]
    nlinarith
  · change (Δ / D) ^ 2 = (1 - ξ / E) / 2
    rw [div_pow, hDsq]
    field_simp [hE.ne', hplus.ne']
    nlinarith
  · ext i
    fin_cases i <;>
      simp [nambuMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ξ, E] <;>
      field_simp [hD.ne'] <;>
      nlinarith [hEsq]

/-!
## B. Crossover in the excitation minimum
-/

/-- The unique minimum on the continuum kinetic-energy half line is at `max μ 0`. -/
lemma excitation_min_iff (μ Δ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ η ≥ 0, excitation ε μ Δ ≤ excitation η μ Δ) ↔ ε = max μ 0 := by
  have hmin (η : ℝ) (hη : 0 ≤ η) (hne : η ≠ max μ 0) :
      excitation (max μ 0) μ Δ < excitation η μ Δ := by
    unfold excitation
    apply Real.sqrt_lt_sqrt (by positivity)
    rcases le_or_gt 0 μ with hμ | hμ
    · rw [max_eq_left hμ, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact lt_add_of_pos_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr (max_eq_left hμ ▸ hne)))
    · rw [max_eq_right hμ.le]
      have hp : 0 < η := lt_of_le_of_ne hη (by simpa [max_eq_right hμ.le] using hne.symm)
      nlinarith [mul_pos hp (show 0 < η - 2 * μ by linarith)]
  constructor
  · intro h
    by_contra hne
    exact (hmin ε hε hne).not_ge (h _ (le_max_right _ _))
  · rintro rfl η hη
    by_cases hn : η = max μ 0
    · rw [hn]
    · exact (hmin η hη hn).le

/-!
## C. The number equation at fixed gap
-/

/-- At fixed nonzero gap the occupation response to the chemical potential is strictly positive. -/
lemma hasDerivAt_occupation (ε μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasDerivAt (fun t => occupation ε t Δ) (Δ ^ 2 / (2 * excitation ε μ Δ ^ 3)) μ := by
  let E := excitation ε μ Δ
  have hE : 0 < E := excitation_pos ε μ hΔ
  have hs : E ^ 2 = (ε - μ) ^ 2 + Δ ^ 2 := excitation_sq ε μ Δ
  have hξ : HasDerivAt (fun t => ε - t) (-1) μ := by
    convert (hasDerivAt_const μ ε).sub (hasDerivAt_id μ) using 1
    · rfl
    · norm_num
  have hD : HasDerivAt (fun t => excitation ε t Δ) (-(ε - μ) / E) μ := by
    unfold excitation
    convert ((hξ.pow 2).add_const (Δ ^ 2)).sqrt
      (show (ε - μ) ^ 2 + Δ ^ 2 ≠ 0 by positivity) using 1
    change -(ε - μ) / E = (2 * (ε - μ) ^ (2 - 1) * -1) / (2 * E)
    field_simp [hE.ne']
    ring
  have hd := ((hasDerivAt_const μ (1 : ℝ)).sub (hξ.div hD hE.ne')).div_const 2
  convert hd using 1
  · rfl
  · change Δ ^ 2 / (2 * E ^ 3) =
      (0 - ((-1) * E - (ε - μ) * (-(ε - μ) / E)) / E ^ 2) / 2
    field_simp [hE.ne']
    nlinarith

/-- The spin-summed number density, integrating over the single-spin mode measure. -/
def numberDensity (ν : Measure (Ioi (0 : ℝ))) (μ Δ : ℝ) : ℝ :=
  ∫ ε, 2 * occupation ε μ Δ ∂ν

/-- With a fixed positive gap and a nonzero mode measure, equal physical number densities
require equal chemical potentials. Integrability makes the number equation well-defined. -/
lemma numberDensity_injective (ν : Measure (Ioi (0 : ℝ))) (hν : ν ≠ 0)
    {μ₁ μ₂ Δ : ℝ} (hΔ : 0 < Δ) (h₁ : Integrable (fun ε : Ioi (0 : ℝ) => occupation ε μ₁ Δ) ν)
    (h₂ : Integrable (fun ε : Ioi (0 : ℝ) => occupation ε μ₂ Δ) ν)
    (heq : numberDensity ν μ₁ Δ = numberDensity ν μ₂ Δ) : μ₁ = μ₂ := by
  have hm (ε : Ioi (0 : ℝ)) : StrictMono (fun μ => occupation ε μ Δ) := by
    apply strictMono_of_deriv_pos
    intro μ
    rw [(hasDerivAt_occupation ε μ hΔ).deriv]
    have := excitation_pos ε μ hΔ
    positivity
  have hlt {a b : ℝ} (hab : a < b) (ha : Integrable (fun ε : Ioi (0 : ℝ) => occupation ε a Δ) ν)
      (hb : Integrable (fun ε : Ioi (0 : ℝ) => occupation ε b Δ) ν) :
      numberDensity ν a Δ < numberDensity ν b Δ := by
    have hp (ε : Ioi (0 : ℝ)) : 0 < occupation ε b Δ - occupation ε a Δ :=
      sub_pos.mpr (hm ε hab)
    have hi : 0 < ∫ ε, (occupation ε b Δ - occupation ε a Δ) ∂ν := by
      apply (integral_pos_iff_support_of_nonneg (fun ε => (hp ε).le) (hb.sub ha)).2
      have hs : Function.support (fun ε : Ioi (0 : ℝ) => occupation ε b Δ - occupation ε a Δ) =
          univ := by
        ext ε
        simp [(hp ε).ne']
      rw [hs]
      exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hν)
    rw [integral_sub hb ha] at hi
    unfold numberDensity
    rw [integral_const_mul, integral_const_mul]
    linarith
  rcases lt_trichotomy μ₁ μ₂ with h | h | h
  · exact False.elim ((hlt h h₁ h₂).ne heq)
  · exact h
  · exact False.elim ((hlt h h₂ h₁).ne heq.symm)

/-!
## D. The sign of the renormalized gap equation
-/

/-- The ultraviolet-subtracted zero-temperature gap integrand on the space of positive energies. -/
def gapKernel (μ Δ : ℝ) (ε : Ioi (0 : ℝ)) : ℝ :=
  (1 / (ε : ℝ) - 1 / excitation ε μ Δ) / 2

lemma gapKernel_pos {μ Δ : ℝ} (hμ : μ ≤ 0) (hΔ : 0 < Δ) (ε : Ioi (0 : ℝ)) :
    0 < gapKernel μ Δ ε := by
  have hε : 0 < (ε : ℝ) := ε.prop
  have hlt : (ε : ℝ) < excitation ε μ Δ := by
    apply (sq_lt_sq₀ hε.le (excitation_pos ε μ hΔ).le).mp
    rw [excitation_sq]
    have hx : (ε : ℝ) ^ 2 ≤ ((ε : ℝ) - μ) ^ 2 :=
      pow_le_pow_left₀ hε.le (by linarith) 2
    linarith [sq_pos_of_pos hΔ]
  unfold gapKernel
  exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hε hlt)) (by norm_num)

/-- A paired solution with `1/a ≤ 0` has positive chemical potential, provided the
renormalized gap equation holds for a nonzero measure of positive kinetic energies. -/
lemma chemicalPotential_pos_of_nonpositive_invScatteringLength
    (ν : Measure (Ioi (0 : ℝ))) (hν : ν ≠ 0) {μ Δ c invA : ℝ}
    (hΔ : 0 < Δ) (hc : 0 < c) (ha : invA ≤ 0) (hi : Integrable (gapKernel μ Δ) ν)
    (gapEquation : c * invA = ∫ ε, gapKernel μ Δ ε ∂ν) : 0 < μ := by
  by_contra! hμ
  have hp (ε) : 0 < gapKernel μ Δ ε := gapKernel_pos hμ hΔ ε
  have hint : 0 < ∫ ε, gapKernel μ Δ ε ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun ε => (hp ε).le) hi).2
    have hs : Function.support (gapKernel μ Δ) = univ := by
      ext ε
      simp [(hp ε).ne']
    rw [hs]
    exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hν)
  rw [← gapEquation] at hint
  exact (mul_nonpos_of_nonneg_of_nonpos hc.le ha).not_gt hint

/-!
## E. Scaling the continuum number and gap equations
-/

/-- The spin-summed particle density integral with the three-dimensional
quadratic-dispersion density of states, in units with its fixed prefactor removed. -/
def particleIntegral (μ Δ : ℝ) : ℝ :=
  ∫ ε in Ioi (0 : ℝ), Real.sqrt ε * (2 * occupation ε μ Δ)

/-- The similarly normalized scattering-length integral in the zero-temperature gap equation. -/
def pairingIntegral (μ Δ : ℝ) : ℝ :=
  ∫ ε in Ioi (0 : ℝ), Real.sqrt ε * ((1 / ε - 1 / excitation ε μ Δ) / 2)

private lemma excitation_rescale (ε η : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    excitation (ε * Δ) (η * Δ) Δ = Δ * excitation ε η 1 := by
  unfold excitation
  rw [show (ε * Δ - η * Δ) ^ 2 + Δ ^ 2 = Δ ^ 2 * ((ε - η) ^ 2 + (1 : ℝ) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ.le]

private lemma occupation_rescale (ε η : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    occupation (ε * Δ) (η * Δ) Δ = occupation ε η 1 := by
  unfold occupation
  rw [excitation_rescale ε η hΔ]
  field_simp [hΔ.ne', (excitation_pos ε η zero_lt_one).ne']

/-- With `μ = η Δ` the continuum particle density scales as `Δ √Δ`. -/
lemma particleIntegral_rescale (η : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    particleIntegral (η * Δ) Δ = Δ * Real.sqrt Δ * particleIntegral η 1 := by
  unfold particleIntegral
  calc
    _ = Δ * ∫ ε in Ioi (0 : ℝ), Real.sqrt (ε * Δ) * (2 * occupation (ε * Δ) (η * Δ) Δ) := by
      simpa only [zero_mul, smul_eq_mul] using
        (integral_comp_mul_right_Ioi' (fun ε => Real.sqrt ε * (2 * occupation ε (η * Δ) Δ))
          0 hΔ).symm
    _ = Δ * (Real.sqrt Δ * ∫ ε in Ioi (0 : ℝ), Real.sqrt ε * (2 * occupation ε η 1)) := by
      apply congrArg (fun v : ℝ => Δ * v)
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun ε hε => ?_)
      rw [Real.sqrt_mul (mem_Ioi.mp hε).le, occupation_rescale ε η hΔ]
      ring
    _ = _ := by ring

/-- Along the same rescaling the renormalized gap integral scales as `√Δ`. -/
lemma pairingIntegral_rescale (η : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    pairingIntegral (η * Δ) Δ = Real.sqrt Δ * pairingIntegral η 1 := by
  let f (ε : ℝ) := Real.sqrt ε * ((1 / ε - 1 / excitation ε η 1) / 2)
  have hpoint (ε : ℝ) (he : 0 < ε) :
      Real.sqrt (ε * Δ) * ((1 / (ε * Δ) - 1 / excitation (ε * Δ) (η * Δ) Δ) / 2) =
        (Real.sqrt Δ / Δ) * f ε := by
    rw [Real.sqrt_mul he.le, excitation_rescale ε η hΔ]
    unfold f
    field_simp [hΔ.ne', he.ne', (excitation_pos ε η zero_lt_one).ne']
  unfold pairingIntegral
  calc
    _ = Δ * ∫ ε in Ioi (0 : ℝ),
        Real.sqrt (ε * Δ) * ((1 / (ε * Δ) - 1 / excitation (ε * Δ) (η * Δ) Δ) / 2) := by
      simpa only [zero_mul, smul_eq_mul] using
        (integral_comp_mul_right_Ioi'
          (fun ε => Real.sqrt ε * ((1 / ε - 1 / excitation ε (η * Δ) Δ) / 2)) 0 hΔ).symm
    _ = Δ * ∫ ε in Ioi (0 : ℝ), (Real.sqrt Δ / Δ) * f ε := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun ε hε => hpoint ε hε)
    _ = _ := by
      rw [integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ hΔ.ne']

end ColdAtoms.BCSBEC
