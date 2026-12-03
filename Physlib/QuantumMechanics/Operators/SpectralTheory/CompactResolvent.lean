/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.BirmanSchwinger
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Min-max and Birman–Schwinger counting for compact resolvents

The min-max principle in `MinMax` and the Birman–Schwinger count in `BirmanSchwinger` take as a
hypothesis a lower bound for the form on the orthogonal complement of finitely many
eigenvectors. This file derives that bound from compactness, using the spectral theorem for
compact self-adjoint operators in place of the spectral theorem for unbounded ones.

## i. Overview

**The compact core.** Let `A` be a compact symmetric operator, positive on a closed invariant
subspace `K`. If every positive eigenvalue of `A` on `K` is at most `r`, then
`Re ⟪w, A w⟫ ≤ r ‖w‖²` on `K`. Indeed `‖A|_K‖` is the supremum of the Rayleigh quotient, so it is
a point of the spectrum, and by the Fredholm alternative a nonzero point of the spectrum of a
compact operator is an eigenvalue.

**Compact resolvent.** Let `T` be symmetric with `T ≥ z` as forms, and let `R = (T - z)⁻¹` be
bounded and compact. Let `e₀, …, e_{N-1}` be orthonormal eigenvectors of `T` and suppose every
eigenvector of `T` orthogonal to them has eigenvalue `≥ Λ`. Then `Re ⟪x, T x⟫ ≥ Λ ‖x‖²` for
every `x` in the domain orthogonal to them. On that complement the positive eigenvalues of `R`
are at most `(Λ - z)⁻¹`, so `R ≤ (Λ - z)⁻¹` there, and since `R ≥ 0` this upgrades to
`R ≥ (Λ - z) R²`, which is the claim for `x = R y`. Together with
`LinearPMap.minMaxValue_eq_eigenvalue` this gives the min-max values of an operator with
compact resolvent as its eigenvalues, with no further hypothesis.

**Counting.** If `K_E = W R W†` is compact, `μₙ(H₀ - W†W) < E`, and `f₀, …, f_{m-1}` are
orthonormal eigenvectors of `K_E` with eigenvalues `> 1` such that every eigenvector orthogonal
to them has eigenvalue `≤ 1`, then `n ≤ m`. With `LinearPMap.minMaxValue_le_of_eigen` this is
the count `#{n | μₙ(H₀ - W†W) < E} = #{eigenvalues of K_E above 1}`.

## ii. Key results

- `LinearPMap.re_inner_le_of_isCompactOperator` : the compact core.
- `LinearPMap.le_formValue_of_isCompactOperator` : the lower bound on the complement of
  eigenvectors for an operator with compact resolvent.
- `LinearPMap.minMaxValue_eq_eigenvalue_of_isCompactOperator` : **the min-max principle for an
  operator with compact resolvent**.
- `LinearPMap.le_card_of_minMaxValue_lt` : **Birman–Schwinger counting**, second half.

## iii. Table of contents

- A. The compact core
- B. Bounded inverses of symmetric operators
- C. Compact resolvent
- D. Birman–Schwinger counting

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Theorem XIII.1 and Section XIII.3.

-/

@[expose] public noncomputable section

open Complex Module
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!
## A. The compact core
-/

/-- **The compact core.** A compact symmetric operator `A`, positive on a closed invariant
subspace `K` whose positive eigenvalues on `K` are at most `r`, satisfies
`Re ⟪w, A w⟫ ≤ r ‖w‖²` on `K`. -/
lemma re_inner_le_of_isCompactOperator {A : H →L[ℂ] H}
    (hA : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) (hAc : IsCompactOperator A) {K : Submodule ℂ H}
    (hK : _root_.IsClosed (K : Set H)) (hinv : ∀ w ∈ K, A w ∈ K)
    (hpos : ∀ w ∈ K, 0 ≤ re ⟪w, A w⟫_ℂ) {r : ℝ}
    (heig : ∀ y ∈ K, y ≠ 0 → ∀ μ : ℝ, 0 < μ → A y = (μ : ℂ) • y → μ ≤ r) (hr : 0 ≤ r) :
    ∀ w ∈ K, re ⟪w, A w⟫_ℂ ≤ r * ‖w‖ ^ 2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  intro w hwK
  by_contra! hw
  set S : K →L[ℂ] K := A.restrict hinv
  have hSc : IsCompactOperator S := hAc.restrict' hinv
  have hSsym : (S : K →ₗ[ℂ] K).IsSymmetric := fun x y => hA x y
  have hrq_nonneg : ∀ x : K, 0 ≤ S.rayleighQuotient x := fun x => by
    refine div_nonneg ?_ (by positivity)
    change 0 ≤ re ⟪A x, (x : H)⟫_ℂ
    rw [hA]; exact hpos x x.2
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have : Nontrivial K := ⟨⟨⟨w, hwK⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  have hgt : r < ‖S‖ := by
    have hle : S.rayleighQuotient ⟨w, hwK⟩ ≤ ‖S‖ :=
      le_of_abs_le (S.rayleighQuotient_le_norm _)
    have hnorm : 0 < ‖w‖ ^ 2 := by positivity
    have : r < S.rayleighQuotient ⟨w, hwK⟩ := by
      change r < re ⟪A w, w⟫_ℂ / ‖w‖ ^ 2
      rw [lt_div_iff₀ hnorm, hA]; exact hw
    linarith
  have hspec : algebraMap ℝ ℂ ‖S‖ ∈ _root_.spectrum ℂ S := by
    by_contra hns
    obtain ⟨ε, hε, hle⟩ := S.rayleighQuotient_le_of_norm_mem_resolventSet (by
      by_contra h; exact hns h)
    have h1 := S.norm_eq_iSup_rayleighQuotient hSsym
    have h2 : ‖S‖ ≤ ‖S‖ - ε := by
      conv_lhs => rw [h1]
      exact ciSup_le fun x => by rw [abs_of_nonneg (hrq_nonneg x)]; exact hle x
    linarith
  have hne : algebraMap ℝ ℂ ‖S‖ ≠ 0 := by
    rw [Complex.coe_algebraMap, ne_eq, Complex.ofReal_eq_zero]; linarith
  obtain ⟨y, hy⟩ := ((hSc.hasEigenvalue_iff_mem_spectrum hne).mpr hspec).exists_hasEigenvector
  have hSy : S y = algebraMap ℝ ℂ ‖S‖ • y := hy.apply_eq_smul
  have hAy : A y = ((‖S‖ : ℝ) : ℂ) • (y : H) := by
    have := congrArg Subtype.val hSy
    simpa [S] using this
  have hy0 : (y : H) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have := heig y y.2 hy0 ‖S‖ (by linarith) hAy
  linarith

/-!
## B. Bounded inverses of symmetric operators
-/

section Inverse

variable {T : H →ₗ.[ℂ] H} {z : ℝ} {R : H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The bounded inverse of `T - z` for symmetric `T` and real `z` is symmetric. -/
lemma IsBoundedInverseAt.inner_apply_left (hT : T.IsSymmetric) (hR : T.IsBoundedInverseAt (z : ℂ) R)
    (a b : H) : ⟪R a, b⟫_ℂ = ⟪a, R b⟫_ℂ := by
  let xa : T.domain := ⟨R a, hR.mem_domain a⟩
  let xb : T.domain := ⟨R b, hR.mem_domain b⟩
  have ha : T xa - (z : ℂ) • (xa : H) = a := hR.apply_inverse a
  have hb : T xb - (z : ℂ) • (xb : H) = b := hR.apply_inverse b
  calc ⟪R a, b⟫_ℂ = ⟪(xa : H), T xb - (z : ℂ) • (xb : H)⟫_ℂ := by rw [hb]
    _ = ⟪T xa - (z : ℂ) • (xa : H), (xb : H)⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left, ← hT xa xb, inner_smul_right, inner_smul_left,
        Complex.conj_ofReal]
    _ = ⟪a, R b⟫_ℂ := by rw [ha]

omit [CompleteSpace H] in
/-- The bounded inverse of `T - z` is positive when `T ≥ z` as forms. -/
lemma IsBoundedInverseAt.re_inner_apply_nonneg (hR : T.IsBoundedInverseAt (z : ℂ) R)
    (hz : T.IsFormBoundedBelow z) (a : H) : 0 ≤ re ⟪a, R a⟫_ℂ := by
  let x : T.domain := ⟨R a, hR.mem_domain a⟩
  have ha : T x - (z : ℂ) • (x : H) = a := hR.apply_inverse a
  have h := hz x
  have hax : ⟪a, R a⟫_ℂ = ⟪T x - (z : ℂ) • (x : H), (x : H)⟫_ℂ := by
    conv_rhs => rw [ha]
  have : re ⟪a, R a⟫_ℂ = T.formValue x - z * ‖(x : H)‖ ^ 2 := by
    rw [hax, inner_sub_left, inner_smul_left, Complex.sub_re, Complex.conj_ofReal,
      Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  linarith

end Inverse

/-!
## C. Compact resolvent
-/

section Resolvent

variable {T : H →ₗ.[ℂ] H} {N : ℕ} {e : Fin N → T.domain} {ev : Fin N → ℝ}

omit [CompleteSpace H] in
lemma mem_orthogonal_eigenSpan_iff {v : H} :
    v ∈ (eigenSpan e Set.univ)ᗮ ↔ ∀ i, ⟪(e i : H), v⟫_ℂ = 0 := by
  constructor
  · intro hv i
    have hi : (e i : H) ∈ eigenSpan e Set.univ :=
      Submodule.subset_span (Set.mem_image_of_mem (fun j => (e j : H)) (Set.mem_univ i))
    exact Submodule.inner_right_of_mem_orthogonal hi hv
  · intro hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha => by rw [inner_smul_left, ha,
        mul_zero]) hu
    rintro _ ⟨j, -, rfl⟩
    exact hv j

omit [CompleteSpace H] in
lemma inner_eigen_sub (hT : T.IsSymmetric) (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H))
    (z : ℝ) (x : T.domain) (i : Fin N) :
    ⟪(e i : H), T x - (z : ℂ) • (x : H)⟫_ℂ = ((ev i - z : ℝ) : ℂ) * ⟪(e i : H), (x : H)⟫_ℂ := by
  rw [inner_sub_right, ← hT (e i) x, heig, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]

/-- **The lower bound on the complement, from a compact resolvent.** Let `T` be symmetric with
`T ≥ z` and compact `R = (T - z)⁻¹`, and let `eᵢ` be orthonormal eigenvectors. If every
eigenvector orthogonal to all `eᵢ` has eigenvalue `≥ Λ`, then `Re ⟪x, T x⟫ ≥ Λ ‖x‖²` on the
domain orthogonal to all `eᵢ`. -/
lemma le_formValue_of_isCompactOperator (hT : T.IsSymmetric)
    (he : Orthonormal ℂ (fun i => (e i : H))) (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H))
    {z : ℝ} {R : H →L[ℂ] H} (hR : T.IsBoundedInverseAt (z : ℂ) R) (hRc : IsCompactOperator R)
    (hz : T.IsFormBoundedBelow z) {Λ : ℝ}
    (hlow : ∀ x : T.domain, (x : H) ≠ 0 → (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      ∀ μ : ℝ, T x = (μ : ℂ) • (x : H) → Λ ≤ μ) :
    ∀ x : T.domain, (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      Λ * ‖(x : H)‖ ^ 2 ≤ T.formValue x := by
  intro x hx
  rcases le_or_gt Λ z with hΛ | hΛ
  · exact (mul_le_mul_of_nonneg_right hΛ (by positivity)).trans (hz x)
  set K := (eigenSpan e Set.univ)ᗮ
  have hsymR := hR.inner_apply_left hT
  -- the eigenvalues differ from `z`, since `T - z` is injective
  have hevz : ∀ i, ev i ≠ z := by
    intro i h
    have h0 : T (e i) - (z : ℂ) • (e i : H) = 0 := by rw [heig, h, sub_self]
    have := hR.inverse_apply (e i)
    rw [h0, R.map_zero] at this
    have hn : ‖(e i : H)‖ = 1 := he.1 i
    rw [← this, norm_zero] at hn
    exact zero_ne_one hn
  -- `R` maps `K` to `K`
  have hinv : ∀ w ∈ K, R w ∈ K := by
    intro w hw
    rw [mem_orthogonal_eigenSpan_iff] at hw ⊢
    intro i
    let y : T.domain := ⟨R w, hR.mem_domain w⟩
    have h := inner_eigen_sub hT heig z y i
    rw [show T y - (z : ℂ) • (y : H) = w from hR.apply_inverse w, hw i] at h
    have hne : ((ev i - z : ℝ) : ℂ) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]; exact hevz i
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  set r := (Λ - z)⁻¹
  have hr : 0 < r := inv_pos.mpr (sub_pos.mpr hΛ)
  have hcore := re_inner_le_of_isCompactOperator hsymR hRc (Submodule.isClosed_orthogonal _)
    hinv (fun w _ => hR.re_inner_apply_nonneg hz w) (r := r) ?_ hr.le
  swap
  · intro y hyK hy0 μ hμ hRy
    let x' : T.domain := ⟨R y, hR.mem_domain y⟩
    have hx'0 : (x' : H) ≠ 0 := by
      change R y ≠ 0
      rw [hRy]; exact smul_ne_zero (by exact_mod_cast hμ.ne') hy0
    have hTx : T x' = ((z + μ⁻¹ : ℝ) : ℂ) • (x' : H) := by
      have h1 : T x' - (z : ℂ) • (x' : H) = y := hR.apply_inverse y
      have h2 : (x' : H) = (μ : ℂ) • y := hRy
      have h3 : y = (μ⁻¹ : ℂ) • (x' : H) := by
        rw [h2, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hμ.ne'), one_smul]
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_inv, ← h3, ← h1]; abel
    have := hlow x' hx'0 (hinv y hyK) _ hTx
    have hμr : μ⁻¹ ≥ Λ - z := by linarith
    calc μ = (μ⁻¹)⁻¹ := (inv_inv μ).symm
      _ ≤ (Λ - z)⁻¹ := inv_anti₀ (sub_pos.mpr hΛ) hμr
  -- `y = (T - z) x ∈ K` and `R y = x`
  set y : H := T x - (z : ℂ) • (x : H)
  have hyK : y ∈ K := by
    rw [mem_orthogonal_eigenSpan_iff] at hx ⊢
    intro i
    rw [inner_eigen_sub hT heig z x i, hx i, mul_zero]
  have hRy : R y = x := hR.inverse_apply x
  set t := Λ - z
  have ht : t * r = 1 := mul_inv_cancel₀ (sub_pos.mpr hΛ).ne'
  -- positivity of `R` at `y - t x`
  have hv := hR.re_inner_apply_nonneg hz (y - (t : ℂ) • (x : H))
  have hb := hcore x hx
  have hyx : ⟪y, R x⟫_ℂ = ⟪(x : H), (x : H)⟫_ℂ := by rw [← hsymR, hRy]
  have hq : re ⟪y, (x : H)⟫_ℂ = T.formValue x - z * ‖(x : H)‖ ^ 2 := by
    rw [inner_sub_left, inner_smul_left, Complex.sub_re, Complex.conj_ofReal,
      Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have hxx : re ⟪(x : H), (x : H)⟫_ℂ = ‖(x : H)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  have hxR : re ⟪(x : H), R y⟫_ℂ = ‖(x : H)‖ ^ 2 := by rw [hRy, hxx]
  rw [R.map_sub, R.map_smul, hRy, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hyx,
    Complex.conj_ofReal] at hv
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at hv
  rw [hq, hxx] at hv
  have hbt : t * (t * re ⟪(x : H), R x⟫_ℂ) ≤ t * ‖(x : H)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_pos.mpr hΛ).le (sub_pos.mpr hΛ).le)
    calc t * (t * re ⟪(x : H), R x⟫_ℂ) = (t * t) * re ⟪(x : H), R x⟫_ℂ := by ring
      _ ≤ (t * t) * (r * ‖(x : H)‖ ^ 2) := this
      _ = t * ‖(x : H)‖ ^ 2 := by rw [show (t * t) * (r * ‖(x : H)‖ ^ 2) =
            t * (t * r) * ‖(x : H)‖ ^ 2 by ring, ht, mul_one]
  have htdef : Λ * ‖(x : H)‖ ^ 2 = z * ‖(x : H)‖ ^ 2 + t * ‖(x : H)‖ ^ 2 := by
    simp only [t]; ring
  linarith

/-- **The min-max principle for an operator with compact resolvent.** Let `T` be symmetric with
`T ≥ z` and compact `R = (T - z)⁻¹`. Let `e₀, …, e_{N-1}` be orthonormal eigenvectors with
increasing eigenvalues `ev`, all at most `Λ`, and suppose every eigenvector orthogonal to them
has eigenvalue `≥ Λ`. Then `μ_{k+1}(T) = ev k`. -/
theorem minMaxValue_eq_eigenvalue_of_isCompactOperator (hT : T.IsSymmetric)
    (he : Orthonormal ℂ (fun i => (e i : H))) (hmono : Monotone ev)
    (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H))
    {z : ℝ} {R : H →L[ℂ] H} (hR : T.IsBoundedInverseAt (z : ℂ) R) (hRc : IsCompactOperator R)
    (hz : T.IsFormBoundedBelow z) {Λ : ℝ} (hΛ : ∀ i, ev i ≤ Λ)
    (hlow : ∀ x : T.domain, (x : H) ≠ 0 → (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      ∀ μ : ℝ, T x = (μ : ℂ) • (x : H) → Λ ≤ μ) (k : Fin N) :
    T.minMaxValue (k + 1) = ev k :=
  minMaxValue_eq_eigenvalue hT he hmono heig hΛ
    (le_formValue_of_isCompactOperator hT he heig hR hRc hz hlow) k

end Resolvent

/-!
## D. Birman–Schwinger counting
-/

section Counting

variable {H₀ : H →ₗ.[ℂ] H} {E : ℝ} {R W : H →L[ℂ] H}

/-- **Birman–Schwinger counting, second half.** Let `H₀` be symmetric with `H₀ ≥ E`, let
`R = (H₀ - E)⁻¹`, and let `K_E = W R W†` be compact. If `μₙ(H₀ - W†W) < E`, and
`f₀, …, f_{m-1}` are orthonormal eigenvectors of `K_E` with eigenvalues `> 1` such that every
eigenvector orthogonal to them has eigenvalue `≤ 1`, then `n ≤ m`. -/
theorem le_card_of_minMaxValue_lt (hsym : H₀.IsSymmetric)
    (hpos : ∀ ψ, 0 ≤ shiftedForm H₀ E ψ) (hR : H₀.IsBoundedInverseAt (E : ℂ) R)
    (hKc : IsCompactOperator (bsOp W R)) {n : ℕ}
    (hne : ((subPerturbation H₀ W).minMaxLevels n).Nonempty)
    (hlt : (subPerturbation H₀ W).minMaxValue n < E) {m : ℕ} {f : Fin m → H}
    (hf : Orthonormal ℂ f) {κ : Fin m → ℝ} (heig : ∀ i, bsOp W R (f i) = (κ i : ℂ) • f i)
    (hcomplete : ∀ φ ∈ (Submodule.span ℂ (Set.range f))ᗮ, φ ≠ 0 →
      ∀ μ : ℝ, 0 < μ → bsOp W R φ = (μ : ℂ) • φ → μ ≤ 1) :
    n ≤ m := by
  set W' := ContinuousLinearMap.adjoint W
  have hz : H₀.IsFormBoundedBelow E := fun ψ => by
    have := hpos ψ
    rw [shiftedForm_eq] at this
    exact le_of_sub_nonneg this
  have hsymR := hR.inner_apply_left hsym
  have hsymK : ∀ u v, ⟪bsOp W R u, v⟫_ℂ = ⟪u, bsOp W R v⟫_ℂ := by
    intro u v
    change ⟪W (R (W' u)), v⟫_ℂ = ⟪u, W (R (W' v))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hsymR, ContinuousLinearMap.adjoint_inner_left]
  have hposK : ∀ φ, 0 ≤ re ⟪φ, bsOp W R φ⟫_ℂ := fun φ => by
    change 0 ≤ re ⟪φ, W (R (W' φ))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hR.re_inner_apply_nonneg hz _
  set F := Submodule.span ℂ (Set.range f)
  have hmemF : ∀ v, v ∈ Fᗮ ↔ ∀ i, ⟪f i, v⟫_ℂ = 0 := by
    intro v
    constructor
    · intro hv i
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hv
    · intro hv
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha => by rw [inner_smul_left, ha,
          mul_zero]) hu
      rintro _ ⟨j, rfl⟩
      exact hv j
  have hinv : ∀ w ∈ Fᗮ, bsOp W R w ∈ Fᗮ := by
    intro w hw
    rw [hmemF] at hw ⊢
    intro i
    rw [← hsymK, heig, inner_smul_left, hw i, mul_zero]
  have hcore := re_inner_le_of_isCompactOperator hsymK hKc (Submodule.isClosed_orthogonal _)
    hinv (fun w _ => hposK w) hcomplete zero_le_one
  obtain ⟨G, hGdim, hG⟩ := exists_positive_subspace_of_minMaxValue_lt hsym hpos hR hne hlt
  by_contra! hmn
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  have hFdim : finrank ℂ F = m := by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  have hGfin : FiniteDimensional ℂ G := Module.finite_of_finrank_pos (by omega)
  have hrank : Module.rank ℂ F < Module.rank ℂ G := by
    rw [← finrank_eq_rank, ← finrank_eq_rank, hFdim, hGdim]
    exact_mod_cast hmn
  obtain ⟨φ, ⟨hφF, hφG⟩, hφ⟩ := (Submodule.ne_bot_iff _).mp (Submodule.inf_ne_bot_of_rank_lt hrank)
  have h1 := hG φ hφG hφ
  have h2 := hcore φ hφF
  linarith

end Counting

end LinearPMap
