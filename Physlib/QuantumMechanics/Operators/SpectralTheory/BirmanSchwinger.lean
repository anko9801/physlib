/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.MinMax

/-!
# The Birman–Schwinger principle

Eigenvalues of `H₀ - V` below the spectrum of `H₀` correspond to the eigenvalue `1` of the
bounded Birman–Schwinger operator `K_E = W (H₀ - E)⁻¹ U`, where `V = U W`.

## i. Overview

Let `H₀` be an operator, `E` a point at which `H₀ - E` has a bounded inverse `R`, and factor
the perturbation as `V = U W` with bounded `U, W` (for a potential, `W = |V|^{1/2}` and
`U = sgn V |V|^{1/2}`). The Birman–Schwinger operator is `K_E = W R U`.

**Eigenvalues.** `ψ ↦ W ψ` is a linear isomorphism from the eigenspace
`{ψ | (H₀ - E) ψ = V ψ}` of `H₀ - V` at `E` onto the fixed space `{φ | K_E φ = φ}`, with
inverse `φ ↦ R U φ`. So `E` is an eigenvalue of `H₀ - V` exactly when `1` is an eigenvalue of
`K_E`, with the same multiplicity.

**Counting.** Take `U = W†`, so `V = W†W ≥ 0`, let `H₀` be symmetric and `H₀ ≥ E` as forms.
Completing the square gives `Re ⟪φ, K_E φ⟫ ≥ 2 Re ⟪W ψ, φ⟫ - Re ⟪ψ, (H₀ - E) ψ⟫`, and with
`φ = W ψ` this turns a subspace on which `H₀ - V - E` is negative into a subspace of the same
dimension on which `K_E - 1` is positive. Conversely `φ ↦ R W† φ` turns a subspace on which
`Re ⟪K_E φ, φ⟫ < ‖K_E φ‖²` (for example the span of eigenvectors of `K_E` with eigenvalues
`> 1`) into a subspace of the same dimension on which `H₀ - V - E` is negative. Together with
the min-max principle: if `μₙ(H₀ - V) < E` then `K_E - 1` is positive on an `n`-dimensional
subspace, and if `K_E` has `n` orthonormal eigenvectors with eigenvalues `> 1` then
`μₙ(H₀ - V) ≤ E`. This is the counting form `N(E) = #{n | λₙ(K_E) > 1}` of the principle.

## ii. Key results

- `LinearPMap.IsBoundedInverseAt` : `R` is a bounded inverse of `H₀ - E`.
- `LinearPMap.birmanSchwingerEquiv` : the eigenspace of `H₀ - U W` at `E` is isomorphic to the
  fixed space of `K_E = W R U`.
- `LinearPMap.finrank_eigenspace_eq` : **the Birman–Schwinger principle** for multiplicities.
- `LinearPMap.two_re_inner_sub_le` : completing the square.
- `LinearPMap.exists_positive_subspace_of_minMaxValue_lt` : `μₙ(H₀ - W†W) < E` gives an
  `n`-dimensional subspace on which `K_E - 1` is positive.
- `LinearPMap.minMaxValue_le_of_eigen` : `n` eigenvalues of `K_E` above `1` give
  `μₙ(H₀ - W†W) ≤ E`.

## iii. Table of contents

- A. The bounded inverse and the Birman–Schwinger operator
- B. Eigenvalues: the kernel isomorphism
- C. Counting: completing the square
- D. Counting: from `H₀ - V` to `K_E`
- E. Counting: from `K_E` to `H₀ - V`

## iv. References

* M. Birman, *On the spectrum of singular boundary-value problems*, Mat. Sb. 55 (1961).
* J. Schwinger, *On the bound states of a given potential*, Proc. Natl. Acad. Sci. 47 (1961).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Section XIII.3.

-/

@[expose] public noncomputable section

open Complex Module
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. The bounded inverse and the Birman–Schwinger operator
-/

/-- `R` is a bounded inverse of `H₀ - E`: it maps into the domain of `H₀` and inverts `H₀ - E`
from both sides. -/
structure IsBoundedInverseAt (H₀ : H →ₗ.[ℂ] H) (E : ℂ) (R : H →L[ℂ] H) : Prop where
  mem_domain : ∀ x, R x ∈ H₀.domain
  apply_inverse : ∀ x, H₀ ⟨R x, mem_domain x⟩ - E • R x = x
  inverse_apply : ∀ ψ : H₀.domain, R (H₀ ψ - E • (ψ : H)) = ψ

/-- The eigenspace `{ψ ∈ dom H₀ | H₀ ψ - E ψ = U (W ψ)}` of `H₀ - U W` at `E`. -/
def perturbedEigenspace (H₀ : H →ₗ.[ℂ] H) (E : ℂ) (U W : H →L[ℂ] H) :
    Submodule ℂ H₀.domain where
  carrier := {ψ | H₀ ψ - E • (ψ : H) = U (W ψ)}
  add_mem' {a b} ha hb := by
    change H₀ (a + b) - E • ((a + b : H₀.domain) : H) = U (W ((a + b : H₀.domain) : H))
    change H₀ a - E • (a : H) = U (W a) at ha
    change H₀ b - E • (b : H) = U (W b) at hb
    rw [map_add, Submodule.coe_add, W.map_add, U.map_add, ← ha, ← hb, smul_add]
    abel
  zero_mem' := by
    change H₀ 0 - E • ((0 : H₀.domain) : H) = U (W ((0 : H₀.domain) : H))
    simp
  smul_mem' c a ha := by
    change H₀ (c • a) - E • ((c • a : H₀.domain) : H) = U (W ((c • a : H₀.domain) : H))
    change H₀ a - E • (a : H) = U (W a) at ha
    rw [map_smul, Submodule.coe_smul, W.map_smul, U.map_smul, ← ha, smul_sub, smul_comm c E]

/-- The Birman–Schwinger operator `K_E = W R U`. -/
def birmanSchwingerOp (W R U : H →L[ℂ] H) : H →L[ℂ] H := W.comp (R.comp U)

/-- The fixed space `{φ | K φ = φ}` of a bounded operator. -/
def fixedSpace (K : H →L[ℂ] H) : Submodule ℂ H := LinearMap.ker ((K : H →ₗ[ℂ] H) - LinearMap.id)

lemma mem_fixedSpace {K : H →L[ℂ] H} {φ : H} : φ ∈ fixedSpace K ↔ K φ = φ := by
  simp [fixedSpace, sub_eq_zero]

/-!
## B. Eigenvalues: the kernel isomorphism
-/

section Kernel

variable {H₀ : H →ₗ.[ℂ] H} {E : ℂ} {R U W : H →L[ℂ] H} (hR : H₀.IsBoundedInverseAt E R)
include hR

lemma birmanSchwingerOp_apply_of_mem {ψ : H₀.domain} (hψ : ψ ∈ perturbedEigenspace H₀ E U W) :
    birmanSchwingerOp W R U (W ψ) = W ψ := by
  have hψ' : H₀ ψ - E • (ψ : H) = U (W ψ) := hψ
  simp only [birmanSchwingerOp, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [← hψ', hR.inverse_apply]

lemma inverse_mem_perturbedEigenspace {φ : H} (hφ : φ ∈ fixedSpace (birmanSchwingerOp W R U)) :
    (⟨R (U φ), hR.mem_domain _⟩ : H₀.domain) ∈ perturbedEigenspace H₀ E U W := by
  have hK : W (R (U φ)) = φ := mem_fixedSpace.mp hφ
  change H₀ ⟨R (U φ), _⟩ - E • R (U φ) = U (W (R (U φ)))
  rw [hR.apply_inverse, hK]

/-- The Birman–Schwinger isomorphism `ψ ↦ W ψ` from the eigenspace of `H₀ - U W` at `E` onto
the fixed space of `K_E = W R U`, with inverse `φ ↦ R U φ`. -/
def birmanSchwingerEquiv :
    perturbedEigenspace H₀ E U W ≃ₗ[ℂ] fixedSpace (birmanSchwingerOp W R U) where
  toFun ψ := ⟨W ψ, mem_fixedSpace.mpr (birmanSchwingerOp_apply_of_mem hR ψ.2)⟩
  invFun φ := ⟨⟨R (U φ), hR.mem_domain _⟩, inverse_mem_perturbedEigenspace hR φ.2⟩
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp
  left_inv ψ := by
    have hψ : H₀ ψ - E • ((ψ : H₀.domain) : H) = U (W ψ) := ψ.2
    ext
    simp only
    rw [← hψ, hR.inverse_apply]
  right_inv φ := by
    ext
    exact mem_fixedSpace.mp φ.2

/-- **The Birman–Schwinger principle.** The multiplicity of `E` as an eigenvalue of `H₀ - U W`
equals the multiplicity of `1` as an eigenvalue of `K_E = W R U`. -/
theorem finrank_eigenspace_eq :
    finrank ℂ (perturbedEigenspace H₀ E U W) = finrank ℂ (fixedSpace (birmanSchwingerOp W R U)) :=
  (birmanSchwingerEquiv hR).finrank_eq

/-- `E` is an eigenvalue of `H₀ - U W` if and only if `1` is an eigenvalue of `K_E = W R U`. -/
lemma exists_eigenvector_iff :
    (∃ ψ : H₀.domain, ψ ≠ 0 ∧ H₀ ψ - E • (ψ : H) = U (W ψ)) ↔
      ∃ φ : H, φ ≠ 0 ∧ birmanSchwingerOp W R U φ = φ := by
  constructor
  · rintro ⟨ψ, hψ, hψ'⟩
    let x : perturbedEigenspace H₀ E U W := ⟨ψ, hψ'⟩
    refine ⟨(birmanSchwingerEquiv hR x : H), fun h => hψ ?_, mem_fixedSpace.mp
      (birmanSchwingerEquiv hR x).2⟩
    have : birmanSchwingerEquiv hR x = 0 := Subtype.ext h
    simpa [x] using congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).mp this)
  · rintro ⟨φ, hφ, hφ'⟩
    let y : fixedSpace (birmanSchwingerOp W R U) := ⟨φ, mem_fixedSpace.mpr hφ'⟩
    refine ⟨((birmanSchwingerEquiv hR).symm y : H₀.domain), fun h => hφ ?_,
      ((birmanSchwingerEquiv hR).symm y).2⟩
    have : (birmanSchwingerEquiv hR).symm y = 0 := Subtype.ext h
    simpa [y] using congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).mp this)

end Kernel

/-!
## C. Counting: completing the square
-/

section Counting

variable [CompleteSpace H] {H₀ : H →ₗ.[ℂ] H} {E : ℝ} {R W : H →L[ℂ] H}

/-- The form `Re ⟪ψ, (H₀ - E) ψ⟫` of `H₀ - E`. -/
def shiftedForm (H₀ : H →ₗ.[ℂ] H) (E : ℝ) (ψ : H₀.domain) : ℝ :=
  re ⟪(ψ : H), H₀ ψ - (E : ℂ) • (ψ : H)⟫_ℂ

/-- The Birman–Schwinger operator `K_E = W R W†` of the perturbation `W† W`. -/
abbrev bsOp (W R : H →L[ℂ] H) : H →L[ℂ] H := birmanSchwingerOp W R (ContinuousLinearMap.adjoint W)

omit [CompleteSpace H] in
lemma shiftedForm_sub (H₀ : H →ₗ.[ℂ] H) (E : ℝ) (ψ χ : H₀.domain) :
    shiftedForm H₀ E (ψ - χ) = re ⟪(ψ : H) - χ, (H₀ ψ - (E : ℂ) • (ψ : H)) -
      (H₀ χ - (E : ℂ) • (χ : H))⟫_ℂ := by
  simp only [shiftedForm, map_sub, Submodule.coe_sub, smul_sub]
  congr 2; abel

/-- **Completing the square.** If `H₀` is symmetric and `H₀ ≥ E` as forms, then for every
`ψ ∈ dom H₀` and `φ ∈ H`, `2 Re ⟪W ψ, φ⟫ - Re ⟪φ, K_E φ⟫ ≤ Re ⟪ψ, (H₀ - E) ψ⟫`, with equality
at `ψ = R W† φ`. -/
lemma two_re_inner_sub_le (hsym : H₀.IsSymmetric) (hpos : ∀ ψ, 0 ≤ shiftedForm H₀ E ψ)
    (hR : H₀.IsBoundedInverseAt (E : ℂ) R) (ψ : H₀.domain) (φ : H) :
    2 * re ⟪W ψ, φ⟫_ℂ - re ⟪φ, bsOp W R φ⟫_ℂ ≤ shiftedForm H₀ E ψ := by
  set W' := ContinuousLinearMap.adjoint W
  let χ : H₀.domain := ⟨R (W' φ), hR.mem_domain _⟩
  have hχ : H₀ χ - (E : ℂ) • (χ : H) = W' φ := hR.apply_inverse _
  have h := hpos (ψ - χ)
  rw [shiftedForm_sub, hχ] at h
  have h1 : ⟪(ψ : H), W' φ⟫_ℂ = ⟪W ψ, φ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : re ⟪(χ : H), H₀ ψ - (E : ℂ) • (ψ : H)⟫_ℂ = re ⟪W ψ, φ⟫_ℂ := by
    have : ⟪(χ : H), H₀ ψ - (E : ℂ) • (ψ : H)⟫_ℂ = ⟪H₀ χ - (E : ℂ) • (χ : H), (ψ : H)⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left, ← hsym χ ψ, inner_smul_right, inner_smul_left,
        Complex.conj_ofReal]
    rw [this, hχ, ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, Complex.conj_re]
  have h3 : re ⟪(χ : H), W' φ⟫_ℂ = re ⟪φ, bsOp W R φ⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
    rfl
  have hexp : ∀ (a b c d : H), re ⟪a - b, c - d⟫_ℂ =
      re ⟪a, c⟫_ℂ - re ⟪a, d⟫_ℂ - re ⟪b, c⟫_ℂ + re ⟪b, d⟫_ℂ := fun a b c d => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re]
    ring
  rw [hexp, h1, h2, h3] at h
  unfold shiftedForm
  linarith

/-!
## D. Counting: from `H₀ - V` to `K_E`
-/

/-- If `H₀ - W†W - E` is negative on a subspace `M` of the domain, then `W`
is injective on `M` and `K_E - 1` is positive on its image. -/
lemma exists_positive_subspace (hsym : H₀.IsSymmetric) (hpos : ∀ ψ, 0 ≤ shiftedForm H₀ E ψ)
    (hR : H₀.IsBoundedInverseAt (E : ℂ) R) {M : Submodule ℂ H} (hM : M ≤ H₀.domain)
    (hneg : ∀ ψ : H₀.domain, (ψ : H) ∈ M → ψ ≠ 0 → shiftedForm H₀ E ψ < ‖W ψ‖ ^ 2) :
    ∃ F : Submodule ℂ H, finrank ℂ F = finrank ℂ M ∧
      ∀ φ ∈ F, φ ≠ 0 → ‖φ‖ ^ 2 < re ⟪φ, bsOp W R φ⟫_ℂ := by
  let f : M →ₗ[ℂ] H := (W : H →ₗ[ℂ] H) ∘ₗ M.subtype
  have hWne : ∀ m : M, m ≠ 0 → W m ≠ 0 := by
    intro m hm hWm
    have hψ : (⟨m, hM m.2⟩ : H₀.domain) ≠ 0 := fun h =>
      hm (Subtype.ext (by simpa using congrArg Subtype.val h))
    have := hneg ⟨m, hM m.2⟩ m.2 hψ
    rw [show W ((⟨m, hM m.2⟩ : H₀.domain) : H) = 0 from hWm, norm_zero, sq, mul_zero] at this
    exact absurd (hpos _) (not_le.mpr this)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    by_contra h
    exact hWne m h hm
  refine ⟨LinearMap.range f, LinearMap.finrank_range_of_inj hinj, ?_⟩
  rintro _ ⟨m, rfl⟩ hφ
  have hm : m ≠ 0 := fun h => hφ (by simp [h])
  have hψ : (⟨m, hM m.2⟩ : H₀.domain) ≠ 0 := fun h =>
    hm (Subtype.ext (by simpa using congrArg Subtype.val h))
  have h1 := two_re_inner_sub_le (W := W) hsym hpos hR ⟨m, hM m.2⟩ (W m)
  have h2 := hneg ⟨m, hM m.2⟩ m.2 hψ
  have h3 : re ⟪W m, W m⟫_ℂ = ‖W m‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  change ‖W m‖ ^ 2 < re ⟪W m, bsOp W R (W m)⟫_ℂ
  change 2 * re ⟪W m, W m⟫_ℂ - _ ≤ _ at h1
  change _ < ‖W m‖ ^ 2 at h2
  linarith

/-- The operator `H₀ - W†W`, with the domain of `H₀`. -/
abbrev subPerturbation (H₀ : H →ₗ.[ℂ] H) (W : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  ((-(ContinuousLinearMap.adjoint W).comp W : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ H₀

lemma formValue_subPerturbation (ψ : H₀.domain) :
    (subPerturbation H₀ W).formValue ψ = re ⟪(ψ : H), H₀ ψ⟫_ℂ - ‖W ψ‖ ^ 2 := by
  have : ⟪(ψ : H), (ContinuousLinearMap.adjoint W) (W ψ)⟫_ℂ = ⟪W ψ, W ψ⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  simp only [formValue, vadd_apply, ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.coe_comp,
    LinearMap.neg_apply, ContinuousLinearMap.coe_coe, Function.comp_apply,
    inner_add_right, inner_neg_right, Complex.add_re, Complex.neg_re]
  rw [this, ← inner_self_eq_norm_sq (𝕜 := ℂ), neg_add_eq_sub]
  rfl

omit [CompleteSpace H] in
lemma shiftedForm_eq (ψ : H₀.domain) :
    shiftedForm H₀ E ψ = re ⟪(ψ : H), H₀ ψ⟫_ℂ - E * ‖(ψ : H)‖ ^ 2 := by
  rw [shiftedForm, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- **Birman–Schwinger counting, first half.** If the `n`-th min-max value of `H₀ - W†W` lies
below `E`, then `K_E - 1` is positive on an `n`-dimensional subspace: `K_E` has at least `n`
eigenvalues above `1` in the min-max sense. -/
lemma exists_positive_subspace_of_minMaxValue_lt (hsym : H₀.IsSymmetric)
    (hpos : ∀ ψ, 0 ≤ shiftedForm H₀ E ψ) (hR : H₀.IsBoundedInverseAt (E : ℂ) R) {n : ℕ}
    (hne : ((subPerturbation H₀ W).minMaxLevels n).Nonempty)
    (hlt : (subPerturbation H₀ W).minMaxValue n < E) :
    ∃ F : Submodule ℂ H, finrank ℂ F = n ∧
      ∀ φ ∈ F, φ ≠ 0 → ‖φ‖ ^ 2 < re ⟪φ, bsOp W R φ⟫_ℂ := by
  obtain ⟨c, ⟨M, hM, hfin, hdim, hbound⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
  rw [← hdim]
  refine exists_positive_subspace hsym hpos hR hM fun ψ hψM hψ => ?_
  have hb := hbound ψ hψM
  rw [formValue_subPerturbation] at hb
  have hψ' : (ψ : H) ≠ 0 := fun h => hψ (Subtype.ext h)
  have hnorm : 0 < ‖(ψ : H)‖ ^ 2 := by positivity
  rw [shiftedForm_eq]
  nlinarith

/-!
## E. Counting: from `K_E` to `H₀ - V`
-/

/-- If `Re ⟪K_E φ, φ⟫ < ‖K_E φ‖²` on a finite-dimensional subspace `F` (away from `0`), then
`R W†` is injective on `F` and `H₀ - W†W - E` is negative on its image. -/
lemma exists_negative_subspace (hR : H₀.IsBoundedInverseAt (E : ℂ) R) {F : Submodule ℂ H}
    [FiniteDimensional ℂ F]
    (hF : ∀ φ ∈ F, φ ≠ 0 → re ⟪bsOp W R φ, φ⟫_ℂ < ‖bsOp W R φ‖ ^ 2) :
    ∃ M : Submodule ℂ H, M ≤ H₀.domain ∧ FiniteDimensional ℂ M ∧ finrank ℂ M = finrank ℂ F ∧
      ∀ ψ : H₀.domain, (ψ : H) ∈ M → ψ ≠ 0 → shiftedForm H₀ E ψ < ‖W ψ‖ ^ 2 := by
  set W' := ContinuousLinearMap.adjoint W
  let f : F →ₗ[ℂ] H := ((R.comp W' : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ F.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    by_contra h
    have hK : bsOp W R φ = 0 := by
      change W (R (W' φ)) = 0
      have : R (W' φ) = 0 := hφ
      rw [this, W.map_zero]
    have := hF φ φ.2 (fun h' => h (Subtype.ext h'))
    rw [hK, inner_zero_left, Complex.zero_re, norm_zero, sq, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨LinearMap.range f, ?_, inferInstance, LinearMap.finrank_range_of_inj hinj, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact hR.mem_domain _
  · rintro ψ ⟨φ, hφ⟩ hψ
    have hψφ : (ψ : H) = R (W' φ) := hφ.symm
    have hψeq : ψ = ⟨R (W' φ), hR.mem_domain _⟩ := Subtype.ext hψφ
    have hφ0 : (φ : H) ≠ 0 := by
      intro h0
      apply hψ
      rw [hψeq]
      ext
      simp [h0]
    subst hψeq
    have happ : H₀ ⟨R (W' φ), hR.mem_domain _⟩ - (E : ℂ) • R (W' φ) = W' φ :=
      hR.apply_inverse _
    have hq : shiftedForm H₀ E ⟨R (W' φ), hR.mem_domain _⟩ = re ⟪bsOp W R φ, φ⟫_ℂ := by
      unfold shiftedForm
      rw [happ, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hq]
    exact hF φ φ.2 hφ0

omit [CompleteSpace H] in
/-- For `k > 1` and `z ≠ 0`, `Re (conj (k z) z) = k |z|² < k² |z|² = Re (conj (k z) (k z))`. -/
lemma re_conj_mul_lt {k : ℝ} (hk : 1 < k) {z : ℂ} (hz : z ≠ 0) :
    re ((starRingEnd ℂ) ((k : ℂ) * z) * z) <
      re ((starRingEnd ℂ) ((k : ℂ) * z) * ((k : ℂ) * z)) := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have e1 : re ((starRingEnd ℂ) ((k : ℂ) * z) * z) = k * Complex.normSq z := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  have e2 : re ((starRingEnd ℂ) ((k : ℂ) * z) * ((k : ℂ) * z)) = k * k * Complex.normSq z := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [e1, e2]
  have := mul_pos (mul_pos (by linarith : (0 : ℝ) < k) (by linarith : (0 : ℝ) < k - 1)) hn
  nlinarith

omit [CompleteSpace H] in
lemma re_conj_mul_le {k : ℝ} (hk : 1 < k) (z : ℂ) :
    re ((starRingEnd ℂ) ((k : ℂ) * z) * z) ≤
      re ((starRingEnd ℂ) ((k : ℂ) * z) * ((k : ℂ) * z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (re_conj_mul_lt hk hz).le

omit [CompleteSpace H] in
/-- On the span of orthonormal eigenvectors of `K_E` with eigenvalues `κᵢ > 1`,
`Re ⟪K_E φ, φ⟫ = ∑ κᵢ |cᵢ|² < ∑ κᵢ² |cᵢ|² = ‖K_E φ‖²` for `φ ≠ 0`. -/
lemma re_inner_lt_of_mem_span {K : H →L[ℂ] H} {n : ℕ} {f : Fin n → H} (hf : Orthonormal ℂ f)
    {κ : Fin n → ℝ} (hκ : ∀ i, 1 < κ i) (heig : ∀ i, K (f i) = (κ i : ℂ) • f i) {φ : H}
    (hφ : φ ∈ Submodule.span ℂ (Set.range f)) (hφ0 : φ ≠ 0) :
    re ⟪K φ, φ⟫_ℂ < ‖K φ‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hφ
  have hKφ : K (∑ i, c i • f i) = ∑ i, (κ i * c i) • f i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [K.map_smul, heig, smul_smul, mul_comm]
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    exact hφ0 (Finset.sum_eq_zero fun i _ => by rw [not_exists_not.mp h i, zero_smul])
  obtain ⟨j, hj⟩ := hc
  rw [hKφ, hf.inner_sum, ← inner_self_eq_norm_sq (𝕜 := ℂ), hf.inner_sum, map_sum,
    Complex.re_sum]
  exact Finset.sum_lt_sum (fun i _ => re_conj_mul_le (hκ i) (c i))
    ⟨j, Finset.mem_univ j, re_conj_mul_lt (hκ j) hj⟩

/-- **Birman–Schwinger counting, second half.** If `K_E` has `n` orthonormal eigenvectors with
eigenvalues `> 1`, then the `n`-th min-max value of `H₀ - W†W` is at most `E`. -/
lemma minMaxValue_le_of_eigen (hpos : ∀ ψ, 0 ≤ shiftedForm H₀ E ψ)
    (hR : H₀.IsBoundedInverseAt (E : ℂ) R) {n : ℕ} (hn : 0 < n) {f : Fin n → H}
    (hf : Orthonormal ℂ f) {κ : Fin n → ℝ} (hκ : ∀ i, 1 < κ i)
    (heig : ∀ i, bsOp W R (f i) = (κ i : ℂ) • f i) :
    (subPerturbation H₀ W).minMaxValue n ≤ E := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  obtain ⟨M, hM, hfin, hdim, hneg⟩ := exists_negative_subspace (W := W) hR
    (F := Submodule.span ℂ (Set.range f))
    (fun φ hφ hφ0 => re_inner_lt_of_mem_span hf hκ heig hφ hφ0)
  rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin] at hdim
  have hbdd : (subPerturbation H₀ W).IsFormBoundedBelow (E - ‖W‖ ^ 2) := fun ψ => by
    rw [formValue_subPerturbation]
    have h1 := hpos ψ
    rw [shiftedForm_eq] at h1
    have h2 : ‖W ψ‖ ≤ ‖W‖ * ‖(ψ : H)‖ := W.le_opNorm _
    have h3 : ‖W ψ‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖(ψ : H)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  rw [← hdim]
  refine minMaxValue_le hbdd hM (hdim ▸ hn) fun ψ hψ => ?_
  rw [formValue_subPerturbation]
  rcases eq_or_ne ψ 0 with rfl | hψ0
  · simp
  · have := hneg ψ hψ hψ0
    rw [shiftedForm_eq] at this
    linarith

end Counting

end LinearPMap
