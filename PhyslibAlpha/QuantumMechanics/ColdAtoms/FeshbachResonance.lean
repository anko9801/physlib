/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.Scattering
/-!
# A magnetic Feshbach resonance in the zero-range model

At positive collision momentum an isolated elastic resonance gives a finite peak and a zero.

## i. Overview

Write `b = B - B₀` for field detuning and `Δ` for the magnetic width. Off resonance the
scattering length is `a = a_bg (1 - Δ/b)`. The amplitude is expressed using its numerator
and denominator separately so that the cross section can be evaluated at resonance itself.
The effective range and inelastic loss are taken to vanish.

## ii. Key results

- `crossSection_off_resonance` recovers the standard finite scattering-length result.
- `crossSection_at_resonance` gives the unitarity peak at the resonance field.
- `crossSection_at_zero_crossing` gives zero a magnetic width away from the pole.

## iii. Table of contents

- A. Field-dependent amplitude
- B. Resonance and zero crossing

## iv. References

- C. Chin, R. Grimm, P. Julienne and E. Tiesinga, *Feshbach Resonances in Ultracold
  Gases*, equation (1), https://arxiv.org/abs/0812.1496.
-/

@[expose] public noncomputable section

namespace ColdAtoms.FeshbachResonance

/-!
## A. Field-dependent amplitude
-/

/-- On-shell zero-range amplitude in terms of the field detuning `b` and magnetic width `Δ`. -/
def amplitude (bg Δ b k : ℝ) : ℂ :=
  let A := bg * (b - Δ)
  (-(A : ℂ)) / (⟨b, k * A⟩ : ℂ)

/-- Distinguishable-particle elastic cross section. -/
def crossSection (bg Δ b k : ℝ) : ℝ := 4 * Real.pi * Complex.normSq (amplitude bg Δ b k)

lemma crossSection_eq (bg Δ b k : ℝ) :
    crossSection bg Δ b k = 4 * Real.pi * (bg * (b - Δ)) ^ 2 /
      (b ^ 2 + (k * (bg * (b - Δ))) ^ 2) := by
  unfold crossSection amplitude
  rw [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_apply]
  dsimp only
  ring

/-- Away from the resonance and the zero crossing, the magnetic model reduces to the
single-channel amplitude with inverse length `1 / (a_bg (1 - Δ/b))`. -/
lemma crossSection_off_resonance {bg Δ b : ℝ} (hb : b ≠ 0) (hA : bg * (b - Δ) ≠ 0) (k : ℝ) :
    crossSection bg Δ b k = Scattering.crossSection (-(bg * (1 - Δ / b))⁻¹) k := by
  have ha : bg * (1 - Δ / b) = bg * (b - Δ) / b := by field_simp
  rw [ha, Scattering.zeroRange_crossSection (div_ne_zero hA hb), crossSection_eq]
  have hd : 0 < b ^ 2 + (k * (bg * (b - Δ))) ^ 2 := by positivity
  have hd' : 0 < 1 + (bg * (b - Δ) / b * k) ^ 2 := by positivity
  field_simp [hd.ne', hd'.ne', hb]

/-!
## B. Resonance and zero crossing
-/

/-- A nonzero background and width give the unitarity peak at zero field detuning. -/
lemma crossSection_at_resonance {bg Δ k : ℝ} (hbg : bg ≠ 0) (hΔ : Δ ≠ 0) (hk : 0 < k) :
    crossSection bg Δ 0 k = 4 * Real.pi / k ^ 2 := by
  rw [crossSection_eq]
  simp only [zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp [hbg, hΔ, hk.ne']

/-- The zero of the scattering length is displaced from the pole by the magnetic width. -/
lemma crossSection_at_zero_crossing (bg k Δ : ℝ) :
    crossSection bg Δ Δ k = 0 := by
  simp [crossSection_eq]

end ColdAtoms.FeshbachResonance
