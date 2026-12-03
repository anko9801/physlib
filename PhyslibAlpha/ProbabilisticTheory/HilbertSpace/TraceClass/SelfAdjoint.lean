/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Analysis.MinimalResolvent
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Kraus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The ordered Banach space of self-adjoint trace-class operators

Self-adjoint trace-class operators form the state space of minimal quantum Markov semigroups.

## i. Overview

The self-adjoint trace-class operators form a closed real subspace of trace class. With the
Loewner order it is an ordered real Banach space whose positive cone is closed and generating,
since every self-adjoint operator is the difference of its positive and negative parts. On the
positive cone the trace norm is the trace. These are the hypotheses of
`ResolventPerturbation`, so the minimal resolvent, Kato's honesty criterion and the
Chebotarev–Fagnola criterion apply to quantum dynamics on trace class.

## ii. Key results

- `SelfAdjointTraceClass.norm_eq_realTrace` : the trace norm of a positive operator is its trace.
- `SelfAdjointTraceClass.exists_sub_eq` : every element is a difference of positive elements.
- `SelfAdjointTraceClass.instOrderClosedTopology` : the positive cone is closed.
- `SelfAdjointTraceClass.restrict_nonneg` : completely positive maps act positively on it.
- `SelfAdjointTraceClass.resolventPerturbation` : resolvent data of a quantum master equation.

## iii. Table of contents

- A. The real Banach space
- B. The Loewner order
- C. The real trace
- D. Resolvent data on trace class

## iv. References

F. Fagnola, *Quantum Markov semigroups and quantum flows*, Proyecciones 18 (1999), no. 3.
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open ContinuousLinearMap
open scoped InnerProductSpace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The real Banach space -/

/-- The self-adjoint trace-class operators, a real subspace of trace class. -/
@[expose] def selfAdjointSubmodule : Submodule ℝ (TraceClass H) where
  carrier := {T | IsSelfAdjoint T.1}
  add_mem' {S T} hS hT := hS.add hT
  zero_mem' := IsSelfAdjoint.zero _
  smul_mem' r T hT := by
    change IsSelfAdjoint ((r : ℂ) • T.1)
    exact IsSelfAdjoint.smul (show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r) hT

/-- The real Banach space of self-adjoint trace-class operators. -/
abbrev SelfAdjointTraceClass := selfAdjointSubmodule H

variable {H}

lemma isClosed_selfAdjointSubmodule :
    IsClosed (selfAdjointSubmodule H : Set (TraceClass H)) := by
  have h := isClosed_eq (continuous_star.comp (operatorMap (H := H)).continuous)
    operatorMap.continuous
  simp only [Function.comp_def, operatorMap_apply] at h
  exact h

instance : CompleteSpace (SelfAdjointTraceClass H) :=
  isClosed_selfAdjointSubmodule.completeSpace_coe

namespace SelfAdjointTraceClass

/-- The underlying bounded operator. -/
@[expose] def op (x : SelfAdjointTraceClass H) : H →L[ℂ] H := x.1.1

lemma isSelfAdjoint_op (x : SelfAdjointTraceClass H) : IsSelfAdjoint (op x) := x.2

lemma op_injective : Function.Injective (op (H := H)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

@[simp] lemma op_add (x y : SelfAdjointTraceClass H) : op (x + y) = op x + op y := rfl

@[simp] lemma op_sub (x y : SelfAdjointTraceClass H) : op (x - y) = op x - op y := rfl

@[simp] lemma op_zero : op (0 : SelfAdjointTraceClass H) = 0 := rfl

/-- The underlying operator as a continuous real-linear map. -/
@[expose] def opCLM : SelfAdjointTraceClass H →L[ℝ] H →L[ℂ] H :=
  (operatorMap.restrictScalars ℝ).comp (selfAdjointSubmodule H).subtypeL

lemma opCLM_apply (x : SelfAdjointTraceClass H) : opCLM x = op x := operatorMap_apply _

/-! ## B. The Loewner order -/

/-- The Loewner order: `x ≤ y` when `y - x` is a positive operator. -/
instance : PartialOrder (SelfAdjointTraceClass H) := PartialOrder.lift op op_injective

lemma le_iff {x y : SelfAdjointTraceClass H} : x ≤ y ↔ op x ≤ op y := Iff.rfl

instance : IsOrderedAddMonoid (SelfAdjointTraceClass H) where
  add_le_add_left a b h c := by
    change op _ ≤ op _
    simp only [op_add]
    exact add_le_add_left (le_iff.1 h) (op c)

/-- The positive cone is closed in the trace norm, since trace-norm convergence implies
operator-norm convergence. -/
instance instOrderClosedTopology : OrderClosedTopology (SelfAdjointTraceClass H) where
  isClosed_le' := by
    have h := isClosed_le (opCLM (H := H)).continuous.fst' (opCLM (H := H)).continuous.snd'
    simp only [opCLM_apply] at h
    exact h

/-- Every self-adjoint trace-class operator is the difference of its positive and negative
parts, which are positive and trace class. -/
lemma exists_sub_eq (x : SelfAdjointTraceClass H) :
    ∃ a b : SelfAdjointTraceClass H, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b := by
  have hx := isSelfAdjoint_op x
  have hp := CFC.posPart_nonneg (op x)
  have hn := CFC.negPart_nonneg (op x)
  refine ⟨⟨⟨(op x)⁺, isTraceClass_posPart_of_isSelfAdjoint hx x.1.2⟩, IsSelfAdjoint.of_nonneg hp⟩,
    ⟨⟨(op x)⁻, isTraceClass_negPart_of_isSelfAdjoint hx x.1.2⟩, IsSelfAdjoint.of_nonneg hn⟩,
    hp, hn, op_injective ?_⟩
  exact (CFC.posPart_sub_negPart (op x) hx).symm

/-! ## C. The real trace -/

/-- The trace of a self-adjoint trace-class operator, which is real. -/
@[expose] def realTrace : SelfAdjointTraceClass H →L[ℝ] ℝ :=
  Complex.reCLM.comp (((tracePairing 1).restrictScalars ℝ).comp (selfAdjointSubmodule H).subtypeL)

lemma realTrace_apply (x : SelfAdjointTraceClass H) : realTrace x = (trace (op x) x.1.2).re := by
  have h : realTrace x = (tracePairing 1 x.1).re := rfl
  rw [h, tracePairing_one_eq_trace]
  rfl

/-- The trace norm of a positive operator is its trace. -/
lemma norm_eq_realTrace {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) : ‖x‖ = realTrace x := by
  have hx' : 0 ≤ x.1.1 := hx
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  change ‖x.1‖ = _
  rw [realTrace_apply]
  change _ = (trace x.1.1 x.1.2).re
  rw [norm_eq_traceNorm, traceNorm_eq_of_hilbertBasis _ b,
    trace_eq_of_hilbertBasis_of_nonneg hx' x.1.2 b,
    Complex.re_tsum (summable_inner_of_nonneg hx' x.1.2 b)]
  simp only [CFC.abs_of_nonneg _ hx']

/-! ## D. Resolvent data on trace class -/

/-- A complex-linear map on trace class that preserves self-adjointness, as a real-linear map
on self-adjoint trace class. -/
@[expose] def restrict (Φ : TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (Φ T).1) :
    SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H :=
  ((Φ.restrictScalars ℝ).comp (selfAdjointSubmodule H).subtypeL).codRestrict _
    fun x => hΦ x.1 x.2

lemma op_restrict (Φ : TraceClass H →L[ℂ] TraceClass H)
    (hΦ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (Φ T).1)
    (x : SelfAdjointTraceClass H) : op (restrict Φ hΦ x) = (Φ x.1).1 := rfl

/-- A completely positive map restricts to a positive map of self-adjoint trace class. -/
lemma restrict_nonneg {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : ∀ T : TraceClass H, IsSelfAdjoint T.1 → IsSelfAdjoint (Φ T).1)
    (hcp : IsCompletelyPositive Φ) {x : SelfAdjointTraceClass H} (hx : 0 ≤ x) :
    0 ≤ restrict Φ hΦ x :=
  hcp.nonneg (T := x.1) hx

/-- Conjugation `T ↦ A T A†` preserves self-adjointness. -/
lemma isSelfAdjoint_kraus (A : H →L[ℂ] H) {T : TraceClass H} (hT : IsSelfAdjoint T.1) :
    IsSelfAdjoint (kraus A T).1 := by
  rw [kraus_apply]
  exact hT.conjugate A

/-- The resolvent data of a quantum master equation on self-adjoint trace class at the rate
`rate`: the free resolvent `R⁰ = (rate - 𝓖)⁻¹`, the jump operator `K = 𝓙 R⁰`, and the
dissipativity relation `rate tr (R⁰ ρ) + tr (K ρ) ≤ tr ρ` on positive states. -/
@[expose] def resolventPerturbation (rate : ℝ) (hrate : 0 < rate)
    (free jump : SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H)
    (hfree : ∀ x, 0 ≤ x → 0 ≤ free x) (hjump : ∀ x, 0 ≤ x → 0 ≤ jump x)
    (hdiss : ∀ x, 0 ≤ x → rate * realTrace (free x) + realTrace (jump x) ≤ realTrace x) :
    ResolventPerturbation (SelfAdjointTraceClass H) where
  tr := realTrace
  norm_le_tr _ hx := (norm_eq_realTrace hx).le
  generating := exists_sub_eq
  rate := rate
  rate_pos := hrate
  free := free
  jump := jump
  free_nonneg := hfree
  jump_nonneg := hjump
  dissipation := hdiss

end SelfAdjointTraceClass

end PhyslibAlpha.ProbabilisticTheory.TraceClass
