/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Kraus

/-!
# Extending sesquilinear maps to trace class

Hilbert-valued bounded sesquilinear maps extend uniquely along rank-one operators.

## i. Overview

Testing a sesquilinear map against a vector gives a bounded operator by Riesz representation.
Pairing this operator with a trace-class input and applying Riesz representation again
recovers a vector in the target Hilbert space.

## ii. Key results

- `liftSesquilinear_rankOne` computes the extension on a rank-one operator.
- `ext_rankOne` determines any continuous linear map on trace class from its rank-one values.

## iii. Table of contents

- A. Testing and extension
- B. Uniqueness

## iv. References

None.
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## A. Testing and extension -/

variable (B : H →L[ℂ] H →L⋆[ℂ] K)

/-- Testing a sesquilinear map against a vector, with the conjugate-linear argument first. -/
private def testedForm (B : H →L[ℂ] H →L⋆[ℂ] K) : K →L[ℂ] H →L⋆[ℂ] H →L[ℂ] ℂ :=
  let C : K →L[ℂ] (H →L⋆[ℂ] K) →L⋆[ℂ] H →L[ℂ] ℂ :=
    (compSL H K ℂ (starRingEnd ℂ) (starRingEnd ℂ) (σ₁₃ := RingHom.id ℂ)).comp
      (innerSL ℂ (E := K)).flip
  { toFun := fun z => (C z).comp B
    map_add' := fun z w => by rw [map_add, add_comp]
    map_smul' := fun c z => by rw [map_smul, smul_comp]; rfl
    cont := C.continuous.clm_comp_const B }

/-- The bounded operator representing the scalar test of the given map. -/
private def testOperator (B : H →L[ℂ] H →L⋆[ℂ] K) : K →L⋆[ℂ] (H →L[ℂ] H) :=
  ((compSL H (StrongDual ℂ H) H (starRingEnd ℂ) (starRingEnd ℂ))
    (toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp (testedForm B)

omit [CompleteSpace K] in
private lemma testOperator_inner (z : K) (x y : H) :
    ⟪testOperator B z x, y⟫_ℂ = ⟪B x y, z⟫_ℂ := by
  exact toDual_symm_apply (𝕜 := ℂ) (x := y) (y := testedForm B z x)

/-- The bounded linear map taking `|x⟩⟨y|` to `B x y`. -/
def liftSesquilinear (B : H →L[ℂ] H →L⋆[ℂ] K) : TraceClass H →L[ℂ] K :=
  let f := (tracePairingLinearIsometry.toContinuousLinearMap.comp (testOperator B)).flip
  (toDual ℂ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((compSL K ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)) (starL ℂ).toContinuousLinearMap).comp f)

private lemma liftSesquilinear_inner (T : TraceClass H) (z : K) :
    ⟪liftSesquilinear B T, z⟫_ℂ = conj (tracePairing (testOperator B z) T) := by
  unfold liftSesquilinear
  rw [ContinuousLinearMap.comp_apply]
  change ⟪(toDual ℂ K).symm _, z⟫_ℂ = _
  rw [toDual_symm_apply]
  change conj (tracePairingLinearIsometry (testOperator B z) T) = _
  rw [tracePairingLinearIsometry_apply]

lemma liftSesquilinear_rankOne (x y : H) :
    liftSesquilinear B (rankOneTraceClass x y) = B x y := by
  apply ext_inner_right ℂ
  intro z
  rw [liftSesquilinear_inner]
  have h := tracePairing_rankOne (testOperator B z) x y
  change tracePairing (testOperator B z) (rankOneTraceClass x y) = _ at h
  rw [h, inner_conj_symm, testOperator_inner]

omit [CompleteSpace K] in
private lemma norm_testOperator_le (z : K) : ‖testOperator B z‖ ≤ ‖B‖ * ‖z‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [← (toDual ℂ H).norm_map (testOperator B z x)]
  apply opNorm_le_bound _ (by positivity)
  intro y
  rw [toDual_apply_apply, testOperator_inner]
  calc ‖⟪B x y, z⟫_ℂ‖ ≤ ‖B x y‖ * ‖z‖ := norm_inner_le_norm ..
       _ ≤ (‖B‖ * ‖x‖ * ‖y‖) * ‖z‖ :=
         mul_le_mul_of_nonneg_right (B.le_opNorm₂ x y) (norm_nonneg _)
       _ = _ := by ring

/-- The extension has exactly the norm of the original bounded sesquilinear map. -/
lemma norm_liftSesquilinear : ‖liftSesquilinear B‖ = ‖B‖ := by
  apply le_antisymm
  · apply (liftSesquilinear B).opNorm_le_bound (norm_nonneg B)
    intro T
    rw [← (toDual ℂ K).norm_map (liftSesquilinear B T)]
    apply opNorm_le_bound _ (by positivity)
    intro z
    rw [toDual_apply_apply, liftSesquilinear_inner, Complex.norm_conj]
    calc ‖tracePairing (testOperator B z) T‖ ≤ ‖tracePairing (testOperator B z)‖ * ‖T‖ :=
          (tracePairing _).le_opNorm T
         _ ≤ (‖B‖ * ‖z‖) * ‖T‖ := by rw [norm_tracePairing]; gcongr; exact norm_testOperator_le B z
         _ = _ := by ring
  · apply opNorm_le_bound₂ _ (norm_nonneg _)
    intro x y
    rw [← liftSesquilinear_rankOne]
    exact ((liftSesquilinear B).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (rankOneTraceClass_norm_le x y) (norm_nonneg _)).trans_eq
        (mul_assoc ..).symm)

/-! ## B. Uniqueness -/

/-- A two-sided action on a rank-one input acts separately on the two waves. -/
lemma sandwich_rankOne (A D : H →L[ℂ] H) (x y : H) :
    sandwich A (star D) (rankOneTraceClass x y) = rankOneTraceClass (A x) (D y) := by
  apply Subtype.ext
  rw [sandwich_apply]
  change (A ∘L InnerProductSpace.rankOne ℂ x y) ∘L D.adjoint =
    InnerProductSpace.rankOne ℂ (A x) (D y)
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, adjoint_adjoint]

/-- A continuous linear map out of trace class is determined by its values on rank-one inputs. -/
lemma ext_rankOne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L M : TraceClass H →L[ℂ] F}
    (h : ∀ x y : H, L (rankOneTraceClass x y) = M (rankOneTraceClass x y)) : L = M := by
  apply ContinuousLinearMap.ext_on rankOneSpan_dense
  rintro T ⟨x, y, he⟩
  exact (show T = rankOneTraceClass x y from Subtype.ext he) ▸ h x y

end PhyslibAlpha.ProbabilisticTheory.TraceClass
