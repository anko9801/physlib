/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import QuantumInfo.Channels.Lindblad
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Davies generators

The generator obtained in the weak-coupling limit, in its secular (Davies) form, is a Lindblad
generator whenever its rate matrices are positive semidefinite.

## i. Overview

In the weak-coupling limit a system with Bohr frequencies `ω` and coupling operators `S_α` evolves
under the Davies generator
`L ρ = -i[H_LS, ρ] + Σ_ω Σ_{αβ} γ_{αβ}(ω) (A_β(ω) ρ A_α(ω)ᴴ - ½ {A_α(ω)ᴴ A_β(ω), ρ})`,
where `A_α(ω)` is the part of `S_α` that lowers the energy by `ω`, `γ(ω)` is the matrix of rates
(the Fourier transform of the bath correlation functions at `ω`) and
`H_LS = Σ_ω Σ_{αβ} σ_{αβ}(ω) A_α(ω)ᴴ A_β(ω)` is the Lamb shift.

When every `γ(ω)` is positive semidefinite, write `γ(ω) = Σ_i v_i v_iᴴ`. The jump operators
`V_{ω,i} = Σ_β conj(v_{iβ}) A_β(ω)` then give `L` the Lindblad form with Hamiltonian `H_LS`, which
is Hermitian when every `σ(ω)` is. By the GKLS theorem `e^{tL}` is completely positive and trace
preserving for `t ≥ 0`.

## ii. Key results

- `MatrixMap.davies` : the Davies generator.
- `MatrixMap.exists_davies_eq_lindbladian` : the Davies generator is of Lindblad form.
- `MatrixMap.davies_evolution` : the Davies semigroup consists of quantum channels.

## iii. Table of contents

- A. The Davies generator
- B. Davies generators are of Lindblad form

## iv. References

- E. B. Davies, *Markovian master equations*, Commun. Math. Phys. 39, 91 (1974).
  https://doi.org/10.1007/BF01608389
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems*, Oxford University Press
  (2002), §3.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

namespace MatrixMap

variable {d : Type*} [Fintype d] [DecidableEq d]
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-! ## A. The Davies generator -/

/-- The map `ρ ↦ X ρ Y`. -/
noncomputable def sandwich (X Y : Matrix d d ℂ) : MatrixMap d d ℂ :=
  LinearMap.mulLeft ℂ X ∘ₗ LinearMap.mulRight ℂ Y

@[simp]
lemma sandwich_apply (X Y ρ : Matrix d d ℂ) : sandwich X Y ρ = X * ρ * Y := by
  simp [sandwich, Matrix.mul_assoc]

/-- The Lamb-shift Hamiltonian `Σ_ω Σ_{αβ} σ_{αβ}(ω) A_α(ω)ᴴ A_β(ω)`. -/
noncomputable def lambShift (A : Ω → ι → Matrix d d ℂ) (σ : Ω → Matrix ι ι ℂ) : Matrix d d ℂ :=
  ∑ ω, ∑ α, ∑ β, σ ω α β • ((A ω α)ᴴ * A ω β)

/-- The dissipative part `Σ_ω Σ_{αβ} γ_{αβ}(ω) A_α(ω)ᴴ A_β(ω)` of the effective Hamiltonian. -/
noncomputable def decayMatrix (A : Ω → ι → Matrix d d ℂ) (γ : Ω → Matrix ι ι ℂ) : Matrix d d ℂ :=
  ∑ ω, ∑ α, ∑ β, γ ω α β • ((A ω α)ᴴ * A ω β)

/-- The Davies generator
`ρ ↦ -i[H_LS, ρ] + Σ_ω Σ_{αβ} γ_{αβ}(ω) (A_β(ω) ρ A_α(ω)ᴴ - ½ {A_α(ω)ᴴ A_β(ω), ρ})`
with jump operators `A_α(ω)` at the Bohr frequencies `ω`, rate matrices `γ(ω)` and Lamb shift
`H_LS` built from `σ(ω)`. -/
noncomputable def davies (A : Ω → ι → Matrix d d ℂ) (γ σ : Ω → Matrix ι ι ℂ) :
    MatrixMap d d ℂ :=
  (∑ ω, ∑ α, ∑ β, γ ω α β • sandwich (A ω β) (A ω α)ᴴ) +
    leftRight (-Complex.I • lambShift A σ - (2 : ℂ)⁻¹ • decayMatrix A γ)

omit [DecidableEq d] in
/-- The Lamb shift is Hermitian when the matrices `σ(ω)` are. -/
lemma isHermitian_lambShift (A : Ω → ι → Matrix d d ℂ) {σ : Ω → Matrix ι ι ℂ}
    (hσ : ∀ ω, (σ ω).IsHermitian) : (lambShift A σ).IsHermitian := by
  unfold IsHermitian lambShift
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [(hσ ω).apply]

/-! ## B. Davies generators are of Lindblad form -/

omit [DecidableEq d] in
/-- Expanding `Σ_i V_i X V_iᴴ` for `V_i = Σ_β c_{iβ} A_β`. -/
lemma sum_lin_mul_mul_conjTranspose {m : Type*} [Fintype m] (c : m → ι → ℂ)
    (A : ι → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ i, (∑ β, c i β • A β) * X * (∑ α, c i α • A α)ᴴ =
      ∑ α, ∑ β, (∑ i, star (c i α) * c i β) • (A β * X * (A α)ᴴ) := by
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm

omit [DecidableEq d] in
/-- Expanding `Σ_i V_iᴴ V_i` for `V_i = Σ_β c_{iβ} A_β`. -/
lemma sum_conjTranspose_lin_mul_lin {m : Type*} [Fintype m] (c : m → ι → ℂ)
    (A : ι → Matrix d d ℂ) :
    ∑ i, (∑ α, c i α • A α)ᴴ * (∑ β, c i β • A β) =
      ∑ α, ∑ β, (∑ i, star (c i α) * c i β) • ((A α)ᴴ * A β) := by
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_smul, Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]; enter [2, β]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- A Davies generator with positive semidefinite rate matrices is a Lindblad generator, with the
Lamb shift as Hamiltonian. -/
lemma exists_davies_eq_lindbladian (A : Ω → ι → Matrix d d ℂ) {γ : Ω → Matrix ι ι ℂ}
    (hγ : ∀ ω, (γ ω).PosSemidef) (σ : Ω → Matrix ι ι ℂ) :
    ∃ (m : Ω → ℕ) (V : (Σ ω, Fin (m ω)) → Matrix d d ℂ),
      davies A γ σ = lindbladian (lambShift A σ) V := by
  choose m v hv using fun ω => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hγ ω)
  let c : (Σ ω, Fin (m ω)) → ι → ℂ := fun k β => star (v k.1 k.2 β)
  let V : (Σ ω, Fin (m ω)) → Matrix d d ℂ := fun k => ∑ β, c k β • A k.1 β
  have hc : ∀ ω α β, ∑ i : Fin (m ω), star (c ⟨ω, i⟩ α) * c ⟨ω, i⟩ β = γ ω α β := by
    intro ω α β
    rw [hv ω, Matrix.sum_apply]
    simp [c, vecMulVec_apply]
  refine ⟨m, V, ?_⟩
  have hjump : ∀ X : Matrix d d ℂ, ∑ k, V k * X * (V k)ᴴ =
      ∑ ω, ∑ α, ∑ β, γ ω α β • (A ω β * X * (A ω α)ᴴ) := by
    intro X
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [sum_lin_mul_mul_conjTranspose (fun i => c ⟨ω, i⟩) (A ω) X]
    simp only [hc]
  have hdecay : ∑ k, (V k)ᴴ * V k = decayMatrix A γ := by
    rw [Fintype.sum_sigma, decayMatrix]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [sum_conjTranspose_lin_mul_lin (fun i => c ⟨ω, i⟩) (A ω)]
    simp only [hc]
  apply LinearMap.ext
  intro ρ
  rw [lindbladian, hdecay, davies, LinearMap.add_apply, LinearMap.add_apply, of_kraus_apply,
    hjump]
  simp [LinearMap.sum_apply, LinearMap.smul_apply]

/-- **Davies semigroups are quantum channels.** A Davies generator with positive semidefinite
rate matrices and Hermitian Lamb-shift matrices generates completely positive, trace-preserving
maps `e^{tL}` for all `t ≥ 0`. -/
theorem davies_evolution (A : Ω → ι → Matrix d d ℂ) {γ σ : Ω → Matrix ι ι ℂ}
    (hγ : ∀ ω, (γ ω).PosSemidef) (hσ : ∀ ω, (σ ω).IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (evolution (davies A γ σ) t).IsCompletelyPositive ∧
      (evolution (davies A γ σ) t).IsTracePreserving := by
  obtain ⟨m, V, hV⟩ := exists_davies_eq_lindbladian A hγ σ
  rw [hV]
  exact lindbladian_evolution (isHermitian_lambShift A hσ) V ht

end MatrixMap
