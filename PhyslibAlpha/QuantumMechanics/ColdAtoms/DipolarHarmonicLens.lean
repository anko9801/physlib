/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarEuclidean

/-!
# Scalar coefficients of the harmonic lens transform

The width, quadratic phase and effective time solve the harmonic lens equations.

## i. Overview

In oscillator units the Hamiltonian is `-Δ/2 + ν²|x|²/2`. The chart has width
`cos (ν t)`, free time `tan (ν t)/ν` and cubic density factor `cos (ν t)⁻³`.
The phase of the rotating interaction uses laboratory time. The Fourier symbol of the
dipolar interaction is homogeneous of degree zero under the isotropic dilation.

## ii. Key results

- `dipole_dilation` gives invariance of every dipolar symbol entry.
- `chart_rates` gives the three differential identities on the physical chart.

## iii. Table of contents

- A. The harmonic lens chart
- B. Quadratic phase derivatives

## iv. References

- R. Carles, P. A. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*. https://arxiv.org/abs/0805.0716
- D. Baillie and P. B. Blakie, *Rotational tuning of the dipole-dipole interaction in a Bose
  gas of magnetic atoms*. https://arxiv.org/abs/1906.06115
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHarmonicLens

open DipolarEuclidean Filter
open scoped Topology NNReal

/-! ## A. The harmonic lens chart -/

/-- A positive extension of the oscillator width outside the local chart. -/
def width (ν t : ℝ) : ℝ := max (1 / 2) (Real.cos (ν * t))

lemma width_pos (ν t : ℝ) : 0 < width ν t :=
  lt_of_lt_of_le (by norm_num) (le_max_left ..)

lemma width_continuous (ν : ℝ) : Continuous (width ν) := by unfold width; fun_prop

/-- Free Schrödinger time in the oscillator chart. -/
def clock (ν t : ℝ) : ℝ := Real.sin (ν * t) / (ν * width ν t)

/-- The dipolar symbol is unchanged when lens dilation rescales the transfer wave vector. -/
lemma dipole_dilation (a b : Fin 3) (k : Wave) {r : ℝ} (hr : 0 < r) :
    dipoleEntry a b (r • k) = dipoleEntry a b k := by
  by_cases hk : k = 0
  · simp [hk]
  have h : r • k ≠ 0 := smul_ne_zero hr.ne' hk
  simp [dipoleEntry, h, hk, norm_smul, Real.norm_eq_abs, abs_of_pos hr, PiLp.smul_apply,
    smul_eq_mul, mul_div_mul_left, hr.ne']

/-- Coefficient of the quadratic spatial phase. -/
def chirp (ν t : ℝ) : ℝ := -ν * Real.sin (ν * t) / (2 * width ν t)

lemma chart_rates {ν t : ℝ} (hν : 0 < ν) (ht : 1 / 2 < Real.cos (ν * t)) :
    HasDerivAt (fun s => (width ν s)⁻¹) (-2 * chirp ν t / width ν t) t ∧
    HasDerivAt (chirp ν) (-ν ^ 2 / 2 - 2 * chirp ν t ^ 2) t ∧
    HasDerivAt (clock ν) ((width ν t)⁻¹ ^ 2) t := by
  have he : width ν =ᶠ[𝓝 t] fun s => Real.cos (ν * s) := by
    filter_upwards [(Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
      (lt_mem_nhds ht)] with s hs using max_eq_right hs.le
  have hd := (hasDerivAt_id t).const_mul ν
  have hc : HasDerivAt (width ν) (-Real.sin (ν * t) * ν) t :=
    by simpa using hd.cos.congr_of_eventuallyEq he
  have hs := hd.sin
  have hn := (width_pos ν t).ne'
  have hw := he.eq_of_nhds
  have hsin := Real.sin_sq_add_cos_sq (ν * t)
  have hi : HasDerivAt (fun s => (width ν s)⁻¹) (-2 * chirp ν t / width ν t) t := by
    convert hc.inv hn using 1
    dsimp [chirp]; field_simp
  refine ⟨hi, ?_, ?_⟩
  · apply (((hs.const_mul (-ν)).div (hc.const_mul 2) (mul_ne_zero (by norm_num) hn))).congr_deriv
    dsimp [chirp]
    field_simp [hn]
    rw [hw] at *
    ring_nf
  · apply (hs.div (hc.const_mul ν) (mul_ne_zero hν.ne' hn)).congr_deriv
    dsimp
    field_simp [hn, hν.ne']
    rw [hw]
    nlinarith

/-! ## B. Quadratic phase derivatives -/

lemma phase_deriv {f : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => Complex.exp (Complex.I * (f s : ℂ)))
      (Complex.exp (Complex.I * (f t : ℂ)) * (Complex.I * v)) t :=
  (h.ofReal_comp.const_mul Complex.I).cexp

lemma phase_second (a b q : ℝ) :
    deriv (deriv (fun s : ℝ => Complex.exp (Complex.I * ((a + b * s + q * s ^ 2 : ℝ) : ℂ)))) 0 =
      Complex.exp (Complex.I * a) * (2 * Complex.I * q - b ^ 2) := by
  let f (s : ℝ) := a + b * s + q * s ^ 2
  have h (s : ℝ) : HasDerivAt f (b + 2 * q * s) s := by
    apply ((((hasDerivAt_id s).const_mul b).const_add a).add
      (((hasDerivAt_id s).pow 2).const_mul q)).congr_deriv
    simp; ring
  have h' : deriv (fun s => Complex.exp (Complex.I * (f s : ℂ))) =
      fun s => Complex.exp (Complex.I * (f s : ℂ)) * (Complex.I * (b + 2 * q * s : ℝ)) :=
    funext fun s => (phase_deriv (h s)).deriv
  change deriv (deriv (fun s => Complex.exp (Complex.I * (f s : ℂ)))) 0 = _
  rw [h']
  apply ((phase_deriv (h 0)).mul
    ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * q)).const_add b).ofReal_comp.const_mul
      Complex.I)).deriv.trans
  simp [f]; ring_nf; simp [Complex.I_sq]; ring

/-- Free dispersion coefficient for momentum measured in cycles per unit length. -/
abbrev κ : ℝ := 2 * Real.pi ^ 2

end ColdAtoms.DipolarHarmonicLens
