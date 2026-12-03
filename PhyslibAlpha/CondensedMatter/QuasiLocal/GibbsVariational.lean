/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import QuantumInfo.Entropy.Relative

/-!
# The Gibbs variational principle

The Gibbs state minimizes the free energy, and the minimum is `-log Z`.

## i. Overview

Let `h` be a Hermitian matrix on a finite-dimensional space, thought of as `β` times a
Hamiltonian. The partition function is `Z = tr e^{-h}` and the Gibbs state is
`γ = e^{-h} / Z`, a density matrix with full support. Its logarithm is `log γ = -h - log Z`.

For every density matrix `ρ`, Klein's inequality `tr ρ (log ρ - log γ) ≥ 0` (the
nonnegativity of the relative entropy) becomes the Gibbs variational principle

`tr(ρ h) - S(ρ) ≥ -log Z`,

with equality at `ρ = γ`. With `h = β H` this says that the canonical state minimizes the
free energy `tr(ρ H) - S(ρ)/β` and that the minimum is the Helmholtz free energy
`-β⁻¹ log Z`. In the grand canonical case `h = β (H - μ 𝒩)`.

## ii. Key results

- `GibbsVariational.log_gibbsState` computes `log γ = -h - log Z`.
- `GibbsVariational.neg_log_partitionFunction_le` is the Gibbs variational principle.
- `GibbsVariational.freeEnergy_gibbsState` is the equality case.

## iii. Table of contents

- A. The partition function and the Gibbs state
- B. The variational principle

## iv. References

- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge
  University Press (2010), Section 2.4.
- D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin (1969), Chapter 2.
-/

@[expose] public noncomputable section

namespace GibbsVariational

open scoped InnerProductSpace RealInnerProductSpace HermitianMat

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-!
## A. The partition function and the Gibbs state
-/

/-- The partition function `Z = tr e^{-h}`. -/
def partitionFunction (h : HermitianMat d ℂ) : ℝ := (-h).exp.trace

lemma partitionFunction_pos (h : HermitianMat d ℂ) : 0 < partitionFunction h :=
  HermitianMat.trace_pos (HermitianMat.exp_pos _)

/-- The Gibbs state `e^{-h} / Z`. -/
def gibbsState (h : HermitianMat d ℂ) : MState d where
  M := (partitionFunction h)⁻¹ • (-h).exp
  nonneg := smul_nonneg (inv_nonneg.2 (partitionFunction_pos h).le) (HermitianMat.exp_nonneg _)
  tr := by
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ (partitionFunction_pos h).ne'

omit [Nonempty d] in
/-- The logarithm undoes the exponential of a Hermitian matrix. -/
lemma log_exp (A : HermitianMat d ℂ) : A.exp.log = A := by
  rw [HermitianMat.exp, HermitianMat.log, ← HermitianMat.cfc_comp_apply]
  simp only [Real.log_exp]
  exact HermitianMat.cfc_id' A

instance (h : HermitianMat d ℂ) : (gibbsState h).M.NonSingular :=
  HermitianMat.nonSingular_smul (isUnit_iff_ne_zero.2 (inv_ne_zero (partitionFunction_pos h).ne'))

/-- The logarithm of the Gibbs state is `-h - log Z`. -/
lemma log_gibbsState (h : HermitianMat d ℂ) :
    (gibbsState h).M.log = -h - Real.log (partitionFunction h) • 1 := by
  change ((partitionFunction h)⁻¹ • (-h).exp).log = _
  rw [HermitianMat.log_smul (inv_ne_zero (partitionFunction_pos h).ne'), log_exp, Real.log_inv,
    neg_smul]
  abel

/-!
## B. The variational principle
-/

/-- The free-energy functional `tr(ρ h) - S(ρ)` in terms of the logarithm of the Gibbs state. -/
lemma inner_log_sub_log_gibbsState (h : HermitianMat d ℂ) (ρ : MState d) :
    ⟪ρ.M, ρ.M.log - (gibbsState h).M.log⟫ =
      ⟪ρ.M, h⟫ - Sᵥₙ ρ + Real.log (partitionFunction h) := by
  rw [log_gibbsState, Sᵥₙ_eq_neg_trace_log, real_inner_comm ρ.M ρ.M.log, inner_sub_right,
    inner_sub_right, inner_neg_right, inner_smul_right, HermitianMat.inner_one, ρ.tr]
  ring

/-- **The Gibbs variational principle.** For every density matrix `ρ`,
`tr(ρ h) - S(ρ) ≥ -log Z`. -/
theorem neg_log_partitionFunction_le (h : HermitianMat d ℂ) (ρ : MState d) :
    -Real.log (partitionFunction h) ≤ ⟪ρ.M, h⟫ - Sᵥₙ ρ := by
  have hk : (gibbsState h).M.ker ≤ ρ.M.ker := by
    rw [HermitianMat.nonSingular_ker_bot]
    exact bot_le
  have := inner_log_sub_log_nonneg hk
  rw [inner_log_sub_log_gibbsState] at this
  linarith

/-- The Gibbs state attains the minimum `-log Z` of the free energy. -/
lemma freeEnergy_gibbsState (h : HermitianMat d ℂ) :
    ⟪(gibbsState h).M, h⟫ - Sᵥₙ (gibbsState h) = -Real.log (partitionFunction h) := by
  have := inner_log_sub_log_gibbsState h (gibbsState h)
  rw [sub_self, inner_zero_right] at this
  linarith

end GibbsVariational
