/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.Basic
public import Physlib.QuantumMechanics.Operators.Symmetric

/-!
# The min-max principle

The variational characterisation of the eigenvalues of a lower semi-bounded symmetric operator
below the rest of its spectrum.

## i. Overview

For an unbounded operator `T` on a Hilbert space `H` we define the min-max values
`μₙ(T) = inf_{M ⊆ dom T, dim M = n} sup_{ψ ∈ M, ‖ψ‖ = 1} Re ⟪ψ, Tψ⟫`. To avoid an inner
supremum, `μₙ(T)` is defined as the infimum of the levels `c` for which some `n`-dimensional
subspace of the domain satisfies `Re ⟪ψ, Tψ⟫ ≤ c ‖ψ‖²`.

The two basic estimates are:
- an upper bound `μₙ(T) ≤ c` from a single `n`-dimensional trial subspace (Rayleigh–Ritz);
- a lower bound `Λ ≤ μₙ(T)` whenever the form is at least `Λ` on the orthogonal complement of a
  subspace of dimension `< n`. Its proof is a dimension count: every `n`-dimensional subspace
  meets that complement.

From these follow the comparison principle (`T ≤ S` as forms implies `μₙ(T) ≤ μₙ(S)`) and the
Courant–Fischer theorem: if `T` is symmetric, has orthonormal eigenvectors `e₀, …, e_{N-1}` with
eigenvalues `λ₀ ≤ … ≤ λ_{N-1}`, and its form is at least `Λ ≥ λ_{N-1}` on the orthogonal
complement of these eigenvectors, then `μ_{k+1}(T) = λₖ` and `Λ ≤ μ_{N+1}(T)`. For a
self-adjoint operator the hypothesis on the complement holds with `Λ` the bottom of the
spectrum above the listed eigenvalues (for example the bottom of the essential spectrum), so
the min-max values enumerate the discrete eigenvalues with multiplicity.

## ii. Key results

- `LinearPMap.minMaxValue` : the min-max values `μₙ(T)`.
- `LinearPMap.minMaxValue_le` : the Rayleigh–Ritz upper bound.
- `LinearPMap.le_minMaxValue` : the lower bound from a subspace of codimension `< n`.
- `LinearPMap.minMaxValue_mono` : the comparison principle.
- `LinearPMap.formValue_eq_sum_add` : the form of a symmetric operator splits along orthonormal
  eigenvectors.
- `LinearPMap.minMaxValue_eq_eigenvalue` : **the Courant–Fischer min-max theorem**.

## iii. Table of contents

- A. The quadratic form and the min-max values
- B. Upper and lower bounds
- C. The comparison principle
- D. Splitting the form along eigenvectors
- E. The Courant–Fischer theorem

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Theorem XIII.1 and Theorem XIII.2.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 4.3.

-/

@[expose] public noncomputable section

open Complex Module
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. The quadratic form and the min-max values
-/

/-- The quadratic form `Re ⟪x, T x⟫` of an operator `T` on its domain. -/
def formValue (T : H →ₗ.[ℂ] H) (x : T.domain) : ℝ := re ⟪(x : H), T x⟫_ℂ

/-- `T` is bounded below by `m` in the sense of quadratic forms: `m ‖x‖² ≤ Re ⟪x, T x⟫`. -/
def IsFormBoundedBelow (T : H →ₗ.[ℂ] H) (m : ℝ) : Prop :=
  ∀ x : T.domain, m * ‖(x : H)‖ ^ 2 ≤ T.formValue x

/-- The levels `c` for which some `n`-dimensional subspace `M` of the domain of `T` satisfies
`Re ⟪x, T x⟫ ≤ c ‖x‖²` for all `x ∈ M`. -/
def minMaxLevels (T : H →ₗ.[ℂ] H) (n : ℕ) : Set ℝ :=
  {c | ∃ M : Submodule ℂ H, M ≤ T.domain ∧ FiniteDimensional ℂ M ∧ finrank ℂ M = n ∧
    ∀ x : T.domain, (x : H) ∈ M → T.formValue x ≤ c * ‖(x : H)‖ ^ 2}

/-- The `n`-th min-max value
`μₙ(T) = inf_{M ⊆ dom T, dim M = n} sup_{x ∈ M, ‖x‖ = 1} Re ⟪x, T x⟫`. -/
def minMaxValue (T : H →ₗ.[ℂ] H) (n : ℕ) : ℝ := sInf (T.minMaxLevels n)

/-- On a finite-dimensional subspace of the domain the form is bounded above by a multiple of
the squared norm, so every finite-dimensional subspace gives a level. -/
lemma minMaxLevels_nonempty {T : H →ₗ.[ℂ] H} {M : Submodule ℂ H} (hM : M ≤ T.domain)
    [FiniteDimensional ℂ M] : (T.minMaxLevels (finrank ℂ M)).Nonempty := by
  let f : M →ₗ[ℂ] H := T.toFun ∘ₗ Submodule.inclusion hM
  let g : M →L[ℂ] H := LinearMap.toContinuousLinearMap f
  refine ⟨‖g‖, M, hM, inferInstance, rfl, fun x hx => ?_⟩
  have hfx : T x = g ⟨x, hx⟩ := rfl
  calc T.formValue x ≤ ‖(x : H)‖ * ‖T x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖(x : H)‖ * (‖g‖ * ‖(x : H)‖) := by
        rw [hfx]
        exact mul_le_mul_of_nonneg_left (g.le_opNorm _) (norm_nonneg _)
    _ = ‖g‖ * ‖(x : H)‖ ^ 2 := by ring

/-!
## B. Upper and lower bounds
-/

lemma le_of_mem_minMaxLevels {T : H →ₗ.[ℂ] H} {m c : ℝ} {n : ℕ} (hT : T.IsFormBoundedBelow m)
    (hn : 0 < n) (hc : c ∈ T.minMaxLevels n) : m ≤ c := by
  obtain ⟨M, hM, hfin, hdim, hbound⟩ := hc
  obtain ⟨y, hy⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ) (M := M)).mp (hdim ▸ hn)
  have hy' : (y : H) ≠ 0 := by simpa using hy
  have hpos : 0 < ‖(y : H)‖ ^ 2 := by positivity
  have := (hT ⟨y, hM y.2⟩).trans (hbound ⟨y, hM y.2⟩ y.2)
  exact le_of_mul_le_mul_right this hpos

lemma bddBelow_minMaxLevels {T : H →ₗ.[ℂ] H} {m : ℝ} {n : ℕ} (hT : T.IsFormBoundedBelow m)
    (hn : 0 < n) : BddBelow (T.minMaxLevels n) :=
  ⟨m, fun _ hc => le_of_mem_minMaxLevels hT hn hc⟩

/-- **Rayleigh–Ritz.** A single `n`-dimensional trial subspace of the domain on which
`Re ⟪x, T x⟫ ≤ c ‖x‖²` bounds the `n`-th min-max value from above. -/
lemma minMaxValue_le {T : H →ₗ.[ℂ] H} {m c : ℝ} (hT : T.IsFormBoundedBelow m)
    {M : Submodule ℂ H} (hM : M ≤ T.domain) [FiniteDimensional ℂ M] (hn : 0 < finrank ℂ M)
    (hbound : ∀ x : T.domain, (x : H) ∈ M → T.formValue x ≤ c * ‖(x : H)‖ ^ 2) :
    T.minMaxValue (finrank ℂ M) ≤ c :=
  csInf_le (bddBelow_minMaxLevels hT hn) ⟨M, hM, inferInstance, rfl, hbound⟩

/-- **The dimension count.** If the form is at least `Λ` on the part of the domain orthogonal to
a subspace `E` of dimension less than `n`, then `Λ ≤ μₙ(T)`: every `n`-dimensional subspace
of the domain contains a nonzero vector orthogonal to `E`. -/
lemma le_minMaxValue {T : H →ₗ.[ℂ] H} {n : ℕ} {Λ : ℝ} (hne : (T.minMaxLevels n).Nonempty)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (hE : finrank ℂ E < n)
    (hgap : ∀ x : T.domain, (x : H) ∈ Eᗮ → Λ * ‖(x : H)‖ ^ 2 ≤ T.formValue x) :
    Λ ≤ T.minMaxValue n := by
  refine le_csInf hne fun c ⟨M, hM, hfin, hdim, hbound⟩ => ?_
  have hrank : Module.rank ℂ E < Module.rank ℂ M := by
    rw [← finrank_eq_rank, ← finrank_eq_rank, hdim]
    exact_mod_cast hE
  obtain ⟨y, ⟨hyE, hyM⟩, hy⟩ := (Submodule.ne_bot_iff _).mp (Submodule.inf_ne_bot_of_rank_lt hrank)
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have := (hgap ⟨y, hM hyM⟩ hyE).trans (hbound ⟨y, hM hyM⟩ hyM)
  exact le_of_mul_le_mul_right this hpos

/-!
## C. The comparison principle
-/

/-- **The comparison principle.** If `dom S ⊆ dom T` and `Re ⟪x, T x⟫ ≤ Re ⟪x, S x⟫` on
`dom S`, then `μₙ(T) ≤ μₙ(S)`. -/
lemma minMaxValue_mono {T S : H →ₗ.[ℂ] H} {m : ℝ} {n : ℕ} (hT : T.IsFormBoundedBelow m)
    (hn : 0 < n) (hne : (S.minMaxLevels n).Nonempty) (hdom : S.domain ≤ T.domain)
    (hle : ∀ x : S.domain, T.formValue ⟨x, hdom x.2⟩ ≤ S.formValue x) :
    T.minMaxValue n ≤ S.minMaxValue n := by
  refine csInf_le_csInf (bddBelow_minMaxLevels hT hn) hne ?_
  rintro c ⟨M, hM, hfin, hdim, hbound⟩
  refine ⟨M, hM.trans hdom, hfin, hdim, fun x hx => ?_⟩
  exact (hle ⟨x, hM hx⟩).trans (hbound ⟨x, hM hx⟩ hx)

/-!
## D. Splitting the form along eigenvectors
-/

section Eigen

variable {T : H →ₗ.[ℂ] H} {N : ℕ} {e : Fin N → T.domain} {ev : Fin N → ℝ}

/-- The span of the vectors `e i` with `i` in a set `s`. -/
abbrev eigenSpan (e : Fin N → T.domain) (s : Set (Fin N)) : Submodule ℂ H :=
  Submodule.span ℂ ((fun i => (e i : H)) '' s)

lemma eigenSpan_le_domain (s : Set (Fin N)) : eigenSpan e s ≤ T.domain :=
  Submodule.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact (e i).2)

lemma inner_eq_zero_of_mem_eigenSpan (he : Orthonormal ℂ (fun i => (e i : H)))
    {s : Set (Fin N)} {i : Fin N} (hi : i ∉ s) {x : H} (hx : x ∈ eigenSpan e s) :
    ⟪(e i : H), x⟫_ℂ = 0 := by
  have : eigenSpan e s ≤ (ℂ ∙ (e i : H))ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (he.2 (fun h => hi (h ▸ hj)))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (this hx)

lemma finrank_eigenSpan (he : Orthonormal ℂ (fun i => (e i : H))) (s : Finset (Fin N)) :
    finrank ℂ (eigenSpan e (s : Set (Fin N))) = s.card := by
  have hli := he.linearIndependent.comp (Subtype.val : s → Fin N) Subtype.val_injective
  have hli' : LinearIndependent ℂ (fun x : (s : Set (Fin N)) => (e x : H)) := hli
  rw [eigenSpan, Set.image_eq_range, finrank_span_eq_card hli']
  simp

/-- The component of `x` orthogonal to all the vectors `e i`. -/
def eigenRemainder (e : Fin N → T.domain) (x : T.domain) : T.domain :=
  x - ∑ i, ⟪(e i : H), (x : H)⟫_ℂ • e i

lemma coe_eigenRemainder (x : T.domain) :
    (eigenRemainder e x : H) = x - ∑ i, ⟪(e i : H), (x : H)⟫_ℂ • (e i : H) := by
  simp [eigenRemainder]

lemma inner_eigenRemainder (he : Orthonormal ℂ (fun i => (e i : H))) (x : T.domain) (j : Fin N) :
    ⟪(e j : H), (eigenRemainder e x : H)⟫_ℂ = 0 := by
  rw [coe_eigenRemainder, inner_sub_right,
    he.inner_right_sum (fun i => ⟪(e i : H), (x : H)⟫_ℂ) (Finset.mem_univ j), sub_self]

lemma inner_eigenRemainder_left (he : Orthonormal ℂ (fun i => (e i : H))) (x : T.domain)
    (j : Fin N) : ⟪(eigenRemainder e x : H), (e j : H)⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_eigenRemainder he]
  simp

lemma eigenRemainder_mem_orthogonal (he : Orthonormal ℂ (fun i => (e i : H))) (x : T.domain) :
    (eigenRemainder e x : H) ∈ (eigenSpan e Set.univ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
    rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha => by rw [inner_smul_left, ha,
      mul_zero]) hu
  rintro _ ⟨j, -, rfl⟩
  exact inner_eigenRemainder he x j

/-- **The form splits along orthonormal eigenvectors.** For a symmetric `T` with orthonormal
eigenvectors `T eᵢ = λᵢ eᵢ`, write `x = ∑ aᵢ eᵢ + y` with `aᵢ = ⟪eᵢ, x⟫` and `y` orthogonal
to every `eᵢ`. Then `Re ⟪x, T x⟫ = ∑ λᵢ |aᵢ|² + Re ⟪y, T y⟫`. -/
lemma formValue_eq_sum_add (hT : T.IsSymmetric) (he : Orthonormal ℂ (fun i => (e i : H)))
    (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H)) (x : T.domain) :
    T.formValue x = ∑ i, ev i * ‖⟪(e i : H), (x : H)⟫_ℂ‖ ^ 2 +
      T.formValue (eigenRemainder e x) := by
  set a : Fin N → ℂ := fun i => ⟪(e i : H), (x : H)⟫_ℂ
  set y := eigenRemainder e x
  set s : T.domain := ∑ i, a i • e i
  have hxs : x = s + y := by simp [y, s, a, eigenRemainder]
  have hs : (s : H) = ∑ i, a i • (e i : H) := by simp [s]
  have hTs : T s = ∑ i, (a i * ev i) • (e i : H) := by
    change T.toFun _ = _
    simp only [s, map_sum, map_smul, LinearPMap.toFun_eq_coe, heig, smul_smul]
  have hyTs : ⟪(y : H), T s⟫_ℂ = 0 := by
    rw [hTs, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_right, inner_eigenRemainder_left he, mul_zero]
  have hsTy : ⟪(s : H), T y⟫_ℂ = 0 := by
    rw [← hT s y, ← inner_conj_symm, hyTs]
    simp
  have hsTs : re ⟪(s : H), T s⟫_ℂ = ∑ i, ev i * ‖a i‖ ^ 2 := by
    rw [hs, hTs, he.inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, RCLike.conj_mul, mul_comm]
    norm_cast
    exact Complex.re_ofReal_mul _ _ |>.trans (by simp only [mul_eq_mul_left_iff]; left; norm_cast)
  have hTx : T x = T s + T y := by rw [hxs, map_add]
  have hx' : (x : H) = s + y := by rw [hxs]; rfl
  have hsplit : re ⟪(x : H), T x⟫_ℂ = re ⟪(s : H), T s⟫_ℂ + re ⟪(y : H), T y⟫_ℂ := by
    rw [hTx, hx', inner_add_left, inner_add_right, inner_add_right, hyTs, hsTy, add_zero,
      zero_add, Complex.add_re]
  unfold formValue
  rw [hsplit, hsTs]

lemma norm_sq_eq_sum_add (he : Orthonormal ℂ (fun i => (e i : H))) (x : T.domain) :
    ‖(x : H)‖ ^ 2 = ∑ i, ‖⟪(e i : H), (x : H)⟫_ℂ‖ ^ 2 + ‖(eigenRemainder e x : H)‖ ^ 2 := by
  set a : Fin N → ℂ := fun i => ⟪(e i : H), (x : H)⟫_ℂ
  have hx : (x : H) = ∑ i, a i • (e i : H) + eigenRemainder e x := by
    rw [coe_eigenRemainder]; abel
  have horth : ⟪∑ i, a i • (e i : H), (eigenRemainder e x : H)⟫_ℂ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, inner_eigenRemainder he, mul_zero]
  have hsum : ‖∑ i, a i • (e i : H)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
    norm_cast
  conv_lhs => rw [hx, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq,
    ← sq, hsum]

/-- A lower bound on the form from the split along eigenvectors: if `ν ≤ Λ` and `ν ≤ λᵢ` for
every `i` with `⟪eᵢ, x⟫ ≠ 0`, then `ν ‖x‖² ≤ Re ⟪x, T x⟫`. -/
lemma le_formValue_of_split (hT : T.IsSymmetric) (he : Orthonormal ℂ (fun i => (e i : H)))
    (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H)) {Λ ν : ℝ}
    (hgap : ∀ x : T.domain, (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      Λ * ‖(x : H)‖ ^ 2 ≤ T.formValue x)
    (hνΛ : ν ≤ Λ) (x : T.domain) (hν : ∀ i, ⟪(e i : H), (x : H)⟫_ℂ ≠ 0 → ν ≤ ev i) :
    ν * ‖(x : H)‖ ^ 2 ≤ T.formValue x := by
  rw [formValue_eq_sum_add hT he heig, norm_sq_eq_sum_add he, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · by_cases hi : ⟪(e i : H), (x : H)⟫_ℂ = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (hν i hi) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right hνΛ (sq_nonneg _)).trans
      (hgap _ (eigenRemainder_mem_orthogonal he x))

/-- An upper bound on the form on the span of eigenvectors: if `λᵢ ≤ ν` for `i ∈ s`, then
`Re ⟪x, T x⟫ ≤ ν ‖x‖²` on the span of `{eᵢ | i ∈ s}`. -/
lemma formValue_le_of_mem_eigenSpan (hT : T.IsSymmetric)
    (he : Orthonormal ℂ (fun i => (e i : H))) (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H))
    {s : Set (Fin N)} {ν : ℝ} (hs : ∀ i ∈ s, ev i ≤ ν) (x : T.domain)
    (hx : (x : H) ∈ eigenSpan e s) : T.formValue x ≤ ν * ‖(x : H)‖ ^ 2 := by
  have hy : (eigenRemainder e x : H) = 0 := by
    have hmem : (eigenRemainder e x : H) ∈ eigenSpan e s := by
      rw [coe_eigenRemainder]
      refine Submodule.sub_mem _ hx (Submodule.sum_mem _ fun i _ => ?_)
      by_cases hi : i ∈ s
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [inner_eq_zero_of_mem_eigenSpan he hi hx, zero_smul]; exact Submodule.zero_mem _
    have hle : eigenSpan e s ≤ eigenSpan e Set.univ :=
      Submodule.span_mono (Set.image_mono (Set.subset_univ _))
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (eigenRemainder_mem_orthogonal he x) _ (hle hmem))
  have hy0 : eigenRemainder e x = 0 := Subtype.ext hy
  rw [formValue_eq_sum_add hT he heig, norm_sq_eq_sum_add he, hy0]
  simp only [formValue, ZeroMemClass.coe_zero, map_zero, inner_zero_right, zero_re, add_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg _)
  · simp [inner_eq_zero_of_mem_eigenSpan he hi hx]

end Eigen

/-!
## E. The Courant–Fischer theorem
-/

/-- **The Courant–Fischer min-max theorem.** Let `T` be symmetric with orthonormal eigenvectors
`e₀, …, e_{N-1}` and eigenvalues `λ₀ ≤ … ≤ λ_{N-1}`, and suppose the form of `T` is at least
`Λ ≥ λ_{N-1}` on the part of the domain orthogonal to all `eᵢ`. Then the `(k+1)`-th min-max
value is the `k`-th eigenvalue. -/
theorem minMaxValue_eq_eigenvalue {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric) {N : ℕ}
    {e : Fin N → T.domain} (he : Orthonormal ℂ (fun i => (e i : H))) {ev : Fin N → ℝ}
    (hmono : Monotone ev) (heig : ∀ i, T (e i) = (ev i : ℂ) • (e i : H)) {Λ : ℝ}
    (hΛ : ∀ i, ev i ≤ Λ)
    (hgap : ∀ x : T.domain, (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      Λ * ‖(x : H)‖ ^ 2 ≤ T.formValue x) (k : Fin N) :
    T.minMaxValue (k + 1) = ev k := by
  have hbdd : T.IsFormBoundedBelow (ev ⟨0, k.pos⟩) := fun x =>
    le_formValue_of_split hT he heig hgap (hΛ _) x fun i _ =>
    hmono (show (⟨0, k.pos⟩ : Fin N) ≤ i from Nat.zero_le _)
  have hdim := finrank_eigenSpan he (Finset.Iic k)
  rw [Fin.card_Iic] at hdim
  have : FiniteDimensional ℂ (eigenSpan e (Finset.Iic k : Set (Fin N))) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  apply le_antisymm
  · have := minMaxValue_le hbdd (eigenSpan_le_domain _) (by omega)
      (formValue_le_of_mem_eigenSpan hT he heig (s := (Finset.Iic k : Set (Fin N)))
        (fun i hi => hmono (Finset.mem_Iic.mp hi)))
    rwa [hdim] at this
  · have hne := minMaxLevels_nonempty (T := T)
      (eigenSpan_le_domain (e := e) ((Finset.Iic k : Finset (Fin N)) : Set (Fin N)))
    rw [hdim] at hne
    have : FiniteDimensional ℂ (eigenSpan e (Finset.Iio k : Set (Fin N))) :=
      FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    refine le_minMaxValue hne (eigenSpan e (Finset.Iio k : Set (Fin N)))
      (by rw [finrank_eigenSpan he, Fin.card_Iio]; omega) fun x hx => ?_
    refine le_formValue_of_split hT he heig hgap (hΛ k) x fun i hi => hmono ?_
    by_contra hlt
    refine hi (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span ?_) hx)
    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_Iio.mpr (not_le.mp hlt)), rfl⟩

/-- Under the hypotheses of `minMaxValue_eq_eigenvalue`, the min-max value after the listed
eigenvalues is at least the bound `Λ` on the orthogonal complement. -/
lemma le_minMaxValue_succ {T : H →ₗ.[ℂ] H} {N : ℕ} {e : Fin N → T.domain}
    (he : Orthonormal ℂ (fun i => (e i : H))) {Λ : ℝ}
    (hne : (T.minMaxLevels (N + 1)).Nonempty)
    (hgap : ∀ x : T.domain, (x : H) ∈ (eigenSpan e Set.univ)ᗮ →
      Λ * ‖(x : H)‖ ^ 2 ≤ T.formValue x) :
    Λ ≤ T.minMaxValue (N + 1) := by
  have : FiniteDimensional ℂ (eigenSpan e Set.univ) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  refine le_minMaxValue hne _ ?_ hgap
  have := finrank_eigenSpan he Finset.univ
  rw [Finset.coe_univ, Finset.card_univ, Fintype.card_fin] at this
  omega

end LinearPMap
