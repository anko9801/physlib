/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.Stone

/-!
# The Duhamel formula

The unitary group of a bounded perturbation `A + V` of a self-adjoint operator `A`, in terms of
the unitary group of `A`.

## i. Overview

If `A` is self-adjoint and `V` is a bounded self-adjoint operator, then `A + V`, defined on the
domain of `A`, is self-adjoint. Its unitary group satisfies the Duhamel formula
`e^{-it(A+V)} = e^{-itA} - i ∫₀ᵗ e^{-i(t-s)A} V e^{-is(A+V)} ds`, which is the basis of the
interaction picture and of time-dependent perturbation theory. The proof differentiates
`s ↦ e^{isA} e^{-is(A+V)} x` for `x` in the domain of `A`, where the two unbounded terms cancel,
and extends to all vectors by density.

## ii. Key results

- `LinearPMap.IsSelfAdjoint.vadd` : a bounded self-adjoint perturbation of a self-adjoint operator
  is self-adjoint.
- `hasDerivAt_apply_of_norm_le` : the product rule for a strongly continuous family of
  contractions applied to a differentiable curve.
- `LinearPMap.IsSelfAdjoint.unitaryGroup_vadd` : **the Duhamel formula**.

## iii. Table of contents

- A. Bounded perturbations of self-adjoint operators
- B. Strongly continuous families of contractions
- C. The Duhamel formula

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Section X.12.

-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. Bounded perturbations of self-adjoint operators
-/

namespace LinearPMap
namespace IsSelfAdjoint

variable [CompleteSpace H] {A : H →ₗ.[ℂ] H} {V : H →L[ℂ] H}

/-- A bounded self-adjoint perturbation of a symmetric operator is symmetric. -/
lemma isFormalAdjoint_vadd (hA : IsSelfAdjoint A) (hV : _root_.IsSelfAdjoint V) :
    ((V : H →ₗ[ℂ] H) +ᵥ A).IsFormalAdjoint ((V : H →ₗ[ℂ] H) +ᵥ A) := fun x y => by
  have h := hV.isSymmetric (x : H) (y : H)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [vadd_apply, vadd_apply, inner_add_left, inner_add_right]
  change ⟪V x, (y : H)⟫_ℂ + ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), V y⟫_ℂ + ⟪(x : H), A y⟫_ℂ
  rw [h, inner_apply_comm hA x y]

/-- The adjoint of `A + V` is contained in `A + V`. -/
lemma adjoint_vadd_le (hA : IsSelfAdjoint A) (hV : _root_.IsSelfAdjoint V) :
    ((V : H →ₗ[ℂ] H) +ᵥ A)† ≤ (V : H →ₗ[ℂ] H) +ᵥ A := by
  set B := (V : H →ₗ[ℂ] H) +ᵥ A
  have hdense : Dense (B.domain : Set H) := hA.dense_domain
  have key (w : B†.domain) : ∃ hw : (w : H) ∈ A.domain, A ⟨w, hw⟩ = B† w - V w := by
    have hx (x : A.domain) : ⟪B† w - V w, (x : H)⟫_ℂ = ⟪(w : H), A x⟫_ℂ := by
      have h := adjoint_isFormalAdjoint hdense w x
      rw [vadd_apply, inner_add_right] at h
      rw [inner_sub_left, h, ← ContinuousLinearMap.coe_coe V, hV.isSymmetric]
      simp
    have hw : (w : H) ∈ A†.domain := mem_adjoint_domain_of_exists _ ⟨_, hx⟩
    obtain ⟨hdom, happly⟩ := LinearPMap.ext_iff.mp (isSelfAdjoint_def.mp hA)
    have hw' : (w : H) ∈ A.domain := hdom ▸ hw
    exact ⟨hw', (happly (hf := hw) (hg := hw')).symm.trans
      (adjoint_apply_eq hA.dense_domain ⟨w, hw⟩ hx)⟩
  refine ⟨fun w hw => (key ⟨w, hw⟩).1, fun x y hxy => ?_⟩
  obtain ⟨hx, h⟩ := key x
  have hy : y = ⟨x, hx⟩ := Subtype.ext hxy.symm
  rw [hy, vadd_apply]
  change _ = V x + A ⟨x, hx⟩
  rw [h, add_sub_cancel]

/-- A bounded self-adjoint perturbation `A + V` of a self-adjoint operator `A`, with the domain of
`A`, is self-adjoint. -/
lemma vadd (hA : IsSelfAdjoint A) (hV : _root_.IsSelfAdjoint V) :
    IsSelfAdjoint ((V : H →ₗ[ℂ] H) +ᵥ A) :=
  isSelfAdjoint_def.mpr <| le_antisymm (adjoint_vadd_le hA hV)
    ((isFormalAdjoint_vadd hA hV).le_adjoint hA.dense_domain)

end IsSelfAdjoint
end LinearPMap

/-!
## B. Strongly continuous families of contractions
-/

/-- Contractions converging strongly, applied to converging vectors, converge. -/
lemma tendsto_apply_of_norm_le {ι : Type*} {l : Filter ι} {U : ι → H →L[ℂ] H}
    {U₀ : H →L[ℂ] H} {z : ι → H} {z₀ : H} (hU : ∀ i, ‖U i‖ ≤ 1)
    (hUz : Tendsto (fun i => U i z₀) l (𝓝 (U₀ z₀))) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => U i (z i)) l (𝓝 (U₀ z₀)) := by
  have h : Tendsto (fun i => U i (z i - z₀)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => ((U i).le_of_opNorm_le (hU i) _).trans (one_mul _).le)
      (tendsto_iff_norm_sub_tendsto_zero.mp hz)
  simpa using h.add hUz

/-- A strongly continuous family of contractions applied to a continuous curve is continuous. -/
lemma continuous_apply_of_norm_le {U : ℝ → H →L[ℂ] H} {z : ℝ → H} (hU : ∀ r, ‖U r‖ ≤ 1)
    (hUc : ∀ v, Continuous fun r => U r v) (hz : Continuous z) :
    Continuous fun r => U r (z r) :=
  continuous_iff_continuousAt.mpr fun r =>
    tendsto_apply_of_norm_le hU ((hUc (z r)).tendsto r) (hz.tendsto r)

/-- **Product rule.** For a strongly continuous family of contractions `U` and a curve `y`
differentiable at `s`, if `r ↦ U r (y s)` has derivative `d` at `s`, then `r ↦ U r (y r)` has
derivative `U s y' + d` at `s`. -/
lemma hasDerivAt_apply_of_norm_le {U : ℝ → H →L[ℂ] H} {y : ℝ → H} {y' d : H} {s : ℝ}
    (hU : ∀ r, ‖U r‖ ≤ 1) (hUc : ∀ v, Continuous fun r => U r v) (hy : HasDerivAt y y' s)
    (hd : HasDerivAt (fun r => U r (y s)) d s) :
    HasDerivAt (fun r => U r (y r)) (U s y' + d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hy hd ⊢
  have hs : Tendsto (fun t : ℝ => s + t) (𝓝[≠] 0) (𝓝 s) := by
    have h : Tendsto (fun t : ℝ => s + t) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_apply_of_norm_le (fun t => hU (s + t)) ((hUc y').tendsto s |>.comp hs) hy
  refine (h1.add hd).congr fun t => ?_
  simp only [map_sub, smul_sub, ContinuousLinearMap.map_smul_of_tower]
  abel

/-!
## C. The Duhamel formula
-/

namespace LinearPMap
namespace IsSelfAdjoint

variable [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {V : H →L[ℂ] H}
  (hV : _root_.IsSelfAdjoint V)

lemma norm_unitaryGroup_le (t : ℝ) : ‖unitaryGroup hA t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [norm_unitaryGroup_apply, one_mul]

lemma unitaryGroup_apply_neg (t : ℝ) (v : H) : unitaryGroup hA t (unitaryGroup hA (-t) v) = v := by
  rw [show unitaryGroup hA t (unitaryGroup hA (-t) v) = unitaryGroup hA (t + -t) v by
    rw [unitaryGroup_add]; rfl, add_neg_cancel, unitaryGroup_zero, one_apply_eq_self]

/-- The derivative of the interaction-picture vector `e^{isA} e^{-is(A+V)} x`. -/
lemma hasDerivAt_interaction (x : ((V : H →ₗ[ℂ] H) +ᵥ A).domain) (s : ℝ) :
    HasDerivAt (fun r => unitaryGroup hA (-r) (unitaryGroup (vadd hA hV) r x))
      (-I • unitaryGroup hA (-s) (V (unitaryGroup (vadd hA hV) s x))) s := by
  set hB := vadd hA hV
  obtain ⟨hy, hBy⟩ := mapsTo_domain hB (unitaryGroup_mem_unitary hB) (unitaryGroup_zero hB)
    (unitaryGroup_add hB) (hasDerivAt_unitaryGroup_zero hB) s x
  have hdA := hasDerivAt_unitaryGroup hA ⟨_, hy⟩ (-s)
  have hd := hdA.scomp s (hasDerivAt_neg s)
  refine (hasDerivAt_apply_of_norm_le (U := fun r => unitaryGroup hA (-r))
    (fun r => norm_unitaryGroup_le hA (-r))
    (fun v => (continuous_unitaryGroup_apply hA v).comp continuous_neg)
    (hasDerivAt_unitaryGroup hB x s) hd).congr_deriv ?_
  rw [← hBy, vadd_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_add, smul_add, neg_one_smul]
  abel

lemma continuous_interaction (x : H) (t : ℝ) :
    Continuous fun s => unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s x)) :=
  continuous_apply_of_norm_le (fun r => norm_unitaryGroup_le hA (t - r))
    (fun v => (continuous_unitaryGroup_apply hA v).comp (continuous_const.sub continuous_id))
    (V.continuous.comp (continuous_unitaryGroup_apply (vadd hA hV) x))

/-- The Duhamel formula on the domain of `A`. -/
lemma unitaryGroup_vadd_of_mem (x : ((V : H →ₗ[ℂ] H) +ᵥ A).domain) (t : ℝ) :
    unitaryGroup (vadd hA hV) t x = unitaryGroup hA t x +
      ∫ s in (0 : ℝ)..t, -I • unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s x)) := by
  have hc : Continuous fun s => -I • unitaryGroup hA (-s) (V (unitaryGroup (vadd hA hV) s x)) := by
    have h := continuous_interaction hA hV x 0
    simp only [zero_sub] at h
    exact h.const_smul (-I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_interaction hA hV x s) (hc.intervalIntegrable 0 t)
  rw [neg_zero, unitaryGroup_zero, unitaryGroup_zero, one_apply_eq_self,
    one_apply_eq_self] at hftc
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (unitaryGroup hA t)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  have hint : (fun s => unitaryGroup hA t (-I • unitaryGroup hA (-s)
      (V (unitaryGroup (vadd hA hV) s x)))) =
      fun s => -I • unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s x)) := by
    funext s
    rw [ContinuousLinearMap.map_smul, sub_eq_add_neg, unitaryGroup_add]
    rfl
  rw [← hint, hcomm, hftc, ContinuousLinearMap.map_sub, unitaryGroup_apply_neg, add_sub_cancel]

/-- The perturbation integral is continuous in the initial vector. -/
lemma continuous_integral_interaction (t : ℝ) :
    Continuous fun v : H =>
      ∫ s in (0 : ℝ)..t, -I • unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s v)) := by
  have hint (v : H) : IntervalIntegrable
      (fun s => -I • unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s v)))
      MeasureTheory.volume 0 t :=
    ((continuous_interaction hA hV v t).const_smul _).intervalIntegrable _ _
  refine (LipschitzWith.of_dist_le' (K := ‖V‖ * |t|) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub (hint a) (hint b)]
  calc
    _ ≤ ‖V‖ * ‖a - b‖ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
        have h : unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s a)) -
            unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s b)) =
            unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s (a - b))) := by
          simp only [ContinuousLinearMap.map_sub]
        rw [← smul_sub, h, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_unitaryGroup_apply]
        exact (V.le_opNorm _).trans_eq (by rw [norm_unitaryGroup_apply])
    _ = _ := by rw [sub_zero]; ring

/-- **The Duhamel formula.** For a self-adjoint `A` and a bounded self-adjoint `V`,
`e^{-it(A+V)} = e^{-itA} - i ∫₀ᵗ e^{-i(t-s)A} V e^{-is(A+V)} ds`. -/
theorem unitaryGroup_vadd (t : ℝ) (x : H) :
    unitaryGroup (vadd hA hV) t x = unitaryGroup hA t x -
      I • ∫ s in (0 : ℝ)..t, unitaryGroup hA (t - s) (V (unitaryGroup (vadd hA hV) s x)) := by
  have h := Continuous.ext_on hA.dense_domain (unitaryGroup (vadd hA hV) t).continuous
    ((unitaryGroup hA t).continuous.add (continuous_integral_interaction hA hV t))
    fun x hx => unitaryGroup_vadd_of_mem hA hV ⟨x, hx⟩ t
  rw [congrFun h x, Pi.add_apply, intervalIntegral.integral_smul, neg_smul, ← sub_eq_add_neg]

end IsSelfAdjoint
end LinearPMap
