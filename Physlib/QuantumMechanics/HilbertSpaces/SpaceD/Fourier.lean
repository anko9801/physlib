/-
Copyright (c) 2026 Adam Bornemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Bornemann
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.SchwartzSubmodule
/-!

# The Fourier transform on `SpaceDHilbertSpace`

## i. Overview

In this module we define the Fourier transform on `SpaceDHilbertSpace d` as a unitary operator.
Mathlib's L² Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ` is a linear isometry
equivalence of `Lp ℂ 2 volume`, hence of `SpaceDHilbertSpace d`, onto itself; packaged as
`fourierUnitary d`.

## ii. Key results

- `fourierUnitary d` : the L² Fourier transform as a unitary
  `SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d`, acting as `𝓕`/`𝓕⁻`
  (`fourierUnitary_apply`, `fourierUnitary_symm_apply`).
- `schwartzIncl_fourier_eq` : `𝓕 (schwartzIncl f) = schwartzIncl (𝓕 f)`.
- `schwartzIncl_fourierInv_eq` : the inverse acts by the inverse Schwartz Fourier transform.
- `fourierUnitary_map_schwartzSubmodule` : `fourierUnitary d` maps the Schwartz submodule onto
  itself.
- `fourierInv_ae_eq_of_integrable` : for integrable `g ∈ L²`, the L² inverse Fourier transform is
  the inverse Fourier integral almost everywhere.
- `ae_norm_le_integral_norm_fourier` : `‖ψ‖_∞ ≤ ∫ ‖𝓕 ψ‖`.

## iii. Table of contents

- A. The Fourier unitary
- B. Action on the Schwartz submodule
- C. Integrable Fourier transforms

## iv. References

* None.
-/

@[expose] public section

namespace QuantumMechanics
namespace SpaceDHilbertSpace

open MeasureTheory
open SchwartzMap
open scoped FourierTransform

variable {d : ℕ}

/-! ## A. The Fourier unitary -/

/-- The L² Fourier transform as a unitary on `SpaceDHilbertSpace d`. -/
noncomputable def fourierUnitary (d : ℕ) :
    SpaceDHilbertSpace d ≃ₗᵢ[ℂ] SpaceDHilbertSpace d := Lp.fourierTransformₗᵢ (Space d) ℂ


/-- `fourierUnitary d` acts as the L² Fourier transform `𝓕`. -/
@[simp]
lemma fourierUnitary_apply (ψ : SpaceDHilbertSpace d) : fourierUnitary d ψ = 𝓕 ψ := rfl

/-- `(fourierUnitary d).symm` acts as the inverse L² Fourier transform `𝓕⁻`. -/
@[simp]
lemma fourierUnitary_symm_apply (ψ : SpaceDHilbertSpace d) : (fourierUnitary d).symm ψ = 𝓕⁻ ψ := rfl

/-! ## B. Action on the Schwartz submodule -/

/-- Applying `fourierUnitary d` to the L² class of a Schwartz map `f` gives the L² class of the
Schwartz Fourier transform `𝓕 f`. -/
lemma schwartzIncl_fourier_eq (f : 𝓢(Space d, ℂ)) :
    𝓕 (schwartzIncl volume f) = schwartzIncl volume (𝓕 f) := SchwartzMap.toLp_fourier_eq f

/-- Applying `𝓕⁻` to the L² class of a Schwartz map `f` gives the L² class of the inverse
Schwartz Fourier transform `𝓕⁻ f`. -/
lemma schwartzIncl_fourierInv_eq (f : 𝓢(Space d, ℂ)) :
    𝓕⁻ (schwartzIncl volume f) = schwartzIncl volume (𝓕⁻ f) :=
  SchwartzMap.toLp_fourierInv_eq f

/-- Pulling the L² class of `𝓕 f` back through the Fourier unitary recovers the L² class of `f`. -/
@[simp]
lemma fourierInv_schwartzIncl_fourier (f : 𝓢(Space d, ℂ)) :
    𝓕⁻ (schwartzIncl volume (𝓕 f)) = schwartzIncl volume f := by
  rw [← schwartzIncl_fourier_eq, FourierPair.fourierInv_fourier_eq]

/-- The Fourier unitary maps the Schwartz submodule onto itself. -/
lemma fourierUnitary_map_schwartzSubmodule :
    (SchwartzSubmodule d).map (fourierUnitary d).toLinearMap = SchwartzSubmodule d := by
  apply le_antisymm
  · rintro x ⟨y, ⟨f, rfl⟩, rfl⟩
    exact ⟨𝓕 f, (schwartzIncl_fourier_eq f).symm⟩
  · rintro x ⟨g, rfl⟩
    exact ⟨𝓕⁻ (schwartzIncl volume g), ⟨𝓕⁻ g, (schwartzIncl_fourierInv_eq g).symm⟩, by simp⟩

/-! ## C. Integrable Fourier transforms -/

/-- The inverse Fourier transform satisfies `∫ 𝓕⁻ φ • g = ∫ φ • 𝓕⁻ g` for a Schwartz `φ` and an
integrable `g`. -/
lemma integral_fourierInv_smul_eq_of_integrable (φ : 𝓢(Space d, ℂ)) {g : Space d → ℂ}
    (hg : Integrable g) : ∫ k, 𝓕⁻ (φ : Space d → ℂ) k • g k = ∫ x, φ x • 𝓕⁻ g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (Space d))
    (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner.neg
    (φ.integrable (μ := volume)) hg
  convert h using 3 with x
  simp [VectorFourier.fourierIntegral, Real.fourierInv_eq, real_inner_comm]

/-- If `g ∈ L²` is integrable, its L² inverse Fourier transform agrees almost everywhere with the
inverse Fourier integral of `g`. -/
lemma fourierInv_ae_eq_of_integrable (g : SpaceDHilbertSpace d)
    (hg : Integrable (g : Space d → ℂ)) :
    ((𝓕⁻ g : SpaceDHilbertSpace d) : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (g : Space d → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner.neg hg).locallyIntegrable fun φ hφ hsupp => ?_
  have h₂ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hsupp.comp_left rfl
  set ψ : 𝓢(Space d, ℂ) := h₂.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have key : ∫ x, ψ x • (𝓕⁻ g : SpaceDHilbertSpace d) x = ∫ x, ψ x • 𝓕⁻ (g : Space d → ℂ) x := by
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
      TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    simp_rw [SchwartzMap.fourierInv_coe]
    exact integral_fourierInv_smul_eq_of_integrable ψ hg
  simpa [ψ, Complex.real_smul] using key

/-- A state with integrable Fourier transform is essentially bounded by `∫ ‖𝓕 ψ‖`. -/
lemma ae_norm_le_integral_norm_fourier (ψ : SpaceDHilbertSpace d)
    (h : Integrable ((𝓕 ψ : SpaceDHilbertSpace d) : Space d → ℂ)) :
    ∀ᵐ x, ‖ψ x‖ ≤ ∫ k, ‖(𝓕 ψ : SpaceDHilbertSpace d) k‖ := by
  have hψ : (𝓕⁻ (𝓕 ψ) : SpaceDHilbertSpace d) = ψ := FourierPair.fourierInv_fourier_eq ψ
  filter_upwards [fourierInv_ae_eq_of_integrable (𝓕 ψ) h] with x hx
  calc ‖ψ x‖ = ‖(𝓕⁻ (𝓕 ψ) : SpaceDHilbertSpace d) x‖ := by rw [hψ]
    _ = ‖𝓕 ((𝓕 ψ : SpaceDHilbertSpace d) : Space d → ℂ) (-x)‖ := by
      rw [hx, Real.fourierInv_eq_fourier_neg]
    _ ≤ _ := Real.norm_fourier_le_integral_norm _ _

end SpaceDHilbertSpace
end QuantumMechanics
