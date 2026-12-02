/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# The Kato–Rellich theorem

A symmetric perturbation that is relatively bounded with bound below one preserves
self-adjointness.

## i. Overview

Let `A` be self-adjoint and `V` symmetric with `dom A ⊆ dom V` and
`‖V x‖ ≤ a ‖A x‖ + b ‖x‖` for some `a < 1`. For `μ > 0` the identity
`‖(A ∓ i μ) x‖² = ‖A x‖² + μ² ‖x‖²` makes the resolvents `(A ∓ i μ)⁻¹` exist with
`‖A (A ∓ i μ)⁻¹‖ ≤ 1` and `‖(A ∓ i μ)⁻¹‖ ≤ 1 / μ`. Hence `V (A ∓ i μ)⁻¹` has norm at most
`a + b / μ`, which is below one for large `μ`. Then `1 + V (A ∓ i μ)⁻¹` is invertible by the
Neumann series, so `A + V ∓ i μ` is onto, and a symmetric operator with both ranges full is
self-adjoint.

## ii. Key results

- `LinearPMap.IsSymmetric.isSelfAdjoint_of_range_sub_eq_top` : a densely defined symmetric
  operator with `T - z` and `T - z̄` onto is self-adjoint.
- `LinearPMap.IsSelfAdjoint.norm_sub_smul_I_sq` : `‖(A - i μ) x‖² = ‖A x‖² + μ² ‖x‖²`.
- `LinearPMap.IsSelfAdjoint.add_of_relBound` : **the Kato–Rellich theorem**.

## iii. Table of contents

- A. Ranges and self-adjointness
- B. Resolvent estimates
- C. The Kato–Rellich theorem

## iv. References

* T. Kato, *Perturbation Theory for Linear Operators*, Theorem V.4.3.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Theorem X.12.
-/

@[expose] public noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →ₗ.[ℂ] H}

/-! ## A. Ranges and self-adjointness -/

omit [CompleteSpace H] in
/-- `T - z` is onto exactly when every vector is `T x - z x` for some `x` in the domain of `T`. -/
lemma range_sub_smul_eq_top_iff (z : ℂ) :
    (T - z • 1).toFun.range = ⊤ ↔ ∀ φ : H, ∃ x : T.domain, T x - z • (x : H) = φ := by
  constructor
  · intro h φ
    obtain ⟨ψ, hψ⟩ := LinearMap.range_eq_top.mp h φ
    exact ⟨⟨(ψ : H), (Submodule.mem_inf.mp ψ.2).1⟩, hψ⟩
  · intro h
    refine LinearMap.range_eq_top.mpr fun φ => ?_
    obtain ⟨x, hx⟩ := h φ
    exact ⟨⟨(x : H), Submodule.mem_inf.mpr ⟨x.2, by simp⟩⟩, hx⟩

/-- A densely defined symmetric operator `T` for which `T - z` and `T - z̄` are both onto is
self-adjoint. -/
lemma IsSymmetric.isSelfAdjoint_of_range_sub_eq_top (hsym : T.IsSymmetric)
    (hdense : T.HasDenseDomain) {z : ℂ} (hz : (T - z • 1).toFun.range = ⊤)
    (hz' : (T - conj z • 1).toFun.range = ⊤) : IsSelfAdjoint T := by
  have hminus := (range_sub_smul_eq_top_iff z).mp hz
  have hplus := (range_sub_smul_eq_top_iff (conj z)).mp hz'
  rw [isSelfAdjoint_def]
  have hle : T ≤ T.adjoint := (isSymmetric_def.mp hsym).le_adjoint hdense
  apply le_antisymm _ hle
  apply le_of_eqLocus_ge
  intro w hw
  let W : T.adjoint.domain := ⟨w, hw⟩
  obtain ⟨x, hx⟩ := hminus (T.adjoint W - z • (W : H))
  set X : T.adjoint.domain := ⟨x, hle.1 x.2⟩ with hX
  have hxeq : T.adjoint X = T x := (hle.2 (x := x) (y := X) rfl).symm
  have hdiff : T.adjoint (W - X) = z • ((W - X) : H) := by
    rw [LinearPMap.map_sub, hxeq, hX, Subtype.coe_mk, smul_sub, sub_eq_sub_iff_sub_eq_sub, hx]
  have hker : ∀ w : T.adjoint.domain, T.adjoint w = z • (w : H) → (w : H) = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := hplus (w : H)
    suffices ⟪(w : H), T v - conj z • (v : H)⟫_ℂ = 0 by
      exact inner_self_eq_zero.mp (hv ▸ this)
    rw [inner_sub_right, inner_smul_right, ← adjoint_isFormalAdjoint hdense w v, hw,
      inner_smul_left]
    ring
  obtain rfl : w = (x : H) := sub_eq_zero.mp (hker (W - X) hdiff)
  exact ⟨hw, x.2, hxeq⟩

/-! ## B. Resolvent estimates -/

namespace IsSelfAdjoint

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
include hA

/-- For self-adjoint `A` and real `μ`, `‖(A - i μ) x‖² = ‖A x‖² + μ² ‖x‖²`. -/
lemma norm_sub_smul_I_sq (μ : ℝ) (x : A.domain) :
    ‖A x - ((μ : ℂ) * I) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + μ ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hre : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
    have h := (LinearPMap.IsSelfAdjoint.isSymmetric hA) x x
    have : conj ⟪A x, (x : H)⟫_ℂ = ⟪A x, (x : H)⟫_ℂ := by
      rw [inner_conj_symm, h]
    exact conj_eq_iff_im.mp this
  rw [@norm_sub_sq ℂ, norm_smul, inner_smul_right]
  have hn : ‖((μ : ℂ) * I)‖ = |μ| := by simp
  rw [hn, mul_pow, sq_abs, RCLike.re_to_complex]
  have : re (((μ : ℂ) * I) * ⟪A x, (x : H)⟫_ℂ) = -μ * (⟪A x, (x : H)⟫_ℂ).im := by
    simp [mul_re]
  rw [this, hre]
  ring

/-- `A - i ν` on the domain of `A`, as a linear map into `H`. -/
def subI (ν : ℝ) : A.domain →ₗ[ℂ] H := A.toFun - ((ν : ℂ) * I) • A.domain.subtype

omit [CompleteSpace H] hA in
lemma subI_apply (ν : ℝ) (x : A.domain) : subI (A := A) ν x = A x - ((ν : ℂ) * I) • (x : H) :=
  rfl

/-- `‖(A - i ν) x‖² = ‖A x‖² + ν² ‖x‖²`, in terms of `subI`. -/
lemma norm_subI_sq (ν : ℝ) (x : A.domain) :
    ‖subI (A := A) ν x‖ ^ 2 = ‖A x‖ ^ 2 + ν ^ 2 * ‖(x : H)‖ ^ 2 :=
  norm_sub_smul_I_sq hA ν x

lemma subI_injective {ν : ℝ} (hν : ν ≠ 0) : Function.Injective (subI (A := A) ν) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := norm_subI_sq hA ν x
  rw [hx, norm_zero] at h
  have ha2 := sq_nonneg ‖A x‖
  have hb2 := mul_nonneg (sq_nonneg ν) (sq_nonneg ‖(x : H)‖)
  have h1 : ν ^ 2 * ‖(x : H)‖ ^ 2 = 0 := by
    rw [zero_pow two_ne_zero] at h
    linarith
  have h2 : ‖(x : H)‖ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hν)
  have h3 : (x : H) = 0 := by simpa using h2
  exact Subtype.ext h3

lemma subI_surjective {ν : ℝ} (hν : ν ≠ 0) : Function.Surjective (subI (A := A) ν) := by
  intro φ
  have hs := sub_smul_surjective hA (z := (ν : ℂ) * I) (by simpa using hν)
  obtain ⟨x, hx⟩ := (range_sub_smul_eq_top_iff ((ν : ℂ) * I)).mp
    (LinearMap.range_eq_top.mpr hs) φ
  exact ⟨x, hx⟩

/-- The resolvent `(A - i ν)⁻¹` as a linear map onto the domain of `A`. -/
def resolventI {ν : ℝ} (hν : ν ≠ 0) : H →ₗ[ℂ] A.domain :=
  (LinearEquiv.ofBijective (subI (A := A) ν) ⟨subI_injective hA hν, subI_surjective hA hν⟩).symm

lemma subI_resolventI {ν : ℝ} (hν : ν ≠ 0) (φ : H) : subI ν (resolventI hA hν φ) = φ :=
  (LinearEquiv.ofBijective (subI (A := A) ν) _).apply_symm_apply φ

/-- `‖A (A - i ν)⁻¹ φ‖ ≤ ‖φ‖`. -/
lemma norm_apply_resolventI_le {ν : ℝ} (hν : ν ≠ 0) (φ : H) :
    ‖A (resolventI hA hν φ)‖ ≤ ‖φ‖ := by
  have h := norm_subI_sq hA ν (resolventI hA hν φ)
  rw [subI_resolventI hA hν] at h
  have h' : ‖A (resolventI hA hν φ)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ν)
      (sq_nonneg ‖((resolventI hA hν φ : A.domain) : H)‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

/-- `|ν| ‖(A - i ν)⁻¹ φ‖ ≤ ‖φ‖`. -/
lemma abs_mul_norm_resolventI_le {ν : ℝ} (hν : ν ≠ 0) (φ : H) :
    |ν| * ‖((resolventI hA hν φ : A.domain) : H)‖ ≤ ‖φ‖ := by
  have h := norm_subI_sq hA ν (resolventI hA hν φ)
  rw [subI_resolventI hA hν] at h
  have h' : (|ν| * ‖((resolventI hA hν φ : A.domain) : H)‖) ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ‖A (resolventI hA hν φ)‖]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h'

end IsSelfAdjoint

/-! ## C. The Kato–Rellich theorem -/

namespace IsSelfAdjoint

variable {A V : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hle : A.domain ≤ V.domain)

omit [CompleteSpace H] in
/-- The domain of `A + V` is the domain of `A`. -/
lemma add_domain_eq' (hle : A.domain ≤ V.domain) : (A + V).domain = A.domain :=
  inf_eq_left.mpr hle

/-- The perturbation `V (A - i ν)⁻¹` as a linear map on `H`. -/
def perturbation {ν : ℝ} (hν : ν ≠ 0) : H →ₗ[ℂ] H :=
  V.toFun ∘ₗ Submodule.inclusion hle ∘ₗ resolventI hA hν

include hA in
/-- The relative bound makes `V (A - i ν)⁻¹` bounded by `a + b / |ν|`. -/
lemma norm_perturbation_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖V (Submodule.inclusion hle x)‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    {ν : ℝ} (hν : ν ≠ 0) (φ : H) :
    ‖perturbation hA hle hν φ‖ ≤ (a + b / |ν|) * ‖φ‖ := by
  have h1 := norm_apply_resolventI_le hA hν φ
  have h2 := abs_mul_norm_resolventI_le hA hν φ
  have hν' : 0 < |ν| := abs_pos.mpr hν
  have h3 : ‖((resolventI hA hν φ : A.domain) : H)‖ ≤ ‖φ‖ / |ν| := by
    rw [le_div_iff₀ hν']; linarith
  calc ‖perturbation hA hle hν φ‖ ≤ a * ‖A (resolventI hA hν φ)‖ +
        b * ‖((resolventI hA hν φ : A.domain) : H)‖ := hbound _
    _ ≤ a * ‖φ‖ + b * (‖φ‖ / |ν|) := by gcongr
    _ = (a + b / |ν|) * ‖φ‖ := by ring

include hA in
/-- If `a + b / |ν| < 1`, then `A + V - i ν` is onto. -/
lemma range_add_sub_eq_top {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖V (Submodule.inclusion hle x)‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    {ν : ℝ} (hν : ν ≠ 0) (hq : a + b / |ν| < 1) :
    (A + V - ((ν : ℂ) * I) • 1).toFun.range = ⊤ := by
  set q := a + b / |ν|
  have hq0 : 0 ≤ q := by positivity
  let K : H →L[ℂ] H := (perturbation hA hle hν).mkContinuous q
    (norm_perturbation_le hA hle ha hb hbound hν)
  have hK : ‖-K‖ < 1 := by
    rw [norm_neg]
    exact (LinearMap.mkContinuous_norm_le _ hq0 _).trans_lt hq
  let u := Units.oneSub (-K) hK
  refine (range_sub_smul_eq_top_iff ((ν : ℂ) * I)).mpr fun ψ => ?_
  set φ := (↑u⁻¹ : H →L[ℂ] H) ψ
  have hφ : φ + K φ = ψ := by
    have h := congrArg (fun T : H →L[ℂ] H => T ψ) u.mul_inv
    change ((1 - (-K)) * ↑u⁻¹) ψ = (1 : H →L[ℂ] H) ψ at h
    simpa [sub_neg_eq_add, φ] using h
  set x := resolventI hA hν φ
  refine ⟨⟨(x : H), by rw [add_domain_eq' hle]; exact x.2⟩, ?_⟩
  rw [add_apply]
  have hAx : A ⟨(x : H), _⟩ = A x := rfl
  have hVx : V ⟨(x : H), _⟩ = V (Submodule.inclusion hle x) := rfl
  rw [hAx, hVx, ← hφ]
  have hsub := subI_resolventI hA hν φ
  rw [subI_apply] at hsub
  change A x + V (Submodule.inclusion hle x) - ((ν : ℂ) * I) • (x : H) = φ + K φ
  rw [show K φ = V (Submodule.inclusion hle x) from rfl, ← hsub]
  abel

include hA in
/-- **Kato–Rellich theorem.** If `A` is self-adjoint, `V` is symmetric with `dom A ⊆ dom V`, and
`‖V x‖ ≤ a ‖A x‖ + b ‖x‖` with `a < 1`, then `A + V` on the domain of `A` is self-adjoint. -/
theorem add_of_relBound (hV : V.IsSymmetric) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hbound : ∀ x : A.domain, ‖V (Submodule.inclusion hle x)‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) :
    IsSelfAdjoint (A + V) := by
  have hdom := add_domain_eq' hle
  have hdense : (A + V).HasDenseDomain := by
    unfold HasDenseDomain; rw [hdom]; exact hA.dense_domain
  have hsym : (A + V).IsSymmetric := by
    intro x y
    rw [add_apply, add_apply, inner_add_left, inner_add_right]
    have h1 := (LinearPMap.IsSelfAdjoint.isSymmetric hA) ⟨(x : H), x.2.1⟩ ⟨(y : H), y.2.1⟩
    have h2 := hV ⟨(x : H), x.2.2⟩ ⟨(y : H), y.2.2⟩
    exact congrArg₂ (· + ·) h1 h2
  set μ := (b + 1) / (1 - a)
  have hμ : 0 < μ := div_pos (by linarith) (by linarith)
  have hq : ∀ ν : ℝ, |ν| = μ → a + b / |ν| < 1 := by
    intro ν hν
    rw [hν, div_div_eq_mul_div]
    have : b * (1 - a) / (b + 1) < 1 - a := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hpos := range_add_sub_eq_top hA hle ha hb hbound hμ.ne' (hq μ (abs_of_pos hμ))
  have hneg := range_add_sub_eq_top hA hle ha hb hbound (neg_ne_zero.mpr hμ.ne')
    (hq (-μ) (by rw [abs_neg, abs_of_pos hμ]))
  refine hsym.isSelfAdjoint_of_range_sub_eq_top hdense hpos ?_
  convert hneg using 3
  simp [map_mul, conj_ofReal, conj_I]

end IsSelfAdjoint

end LinearPMap
