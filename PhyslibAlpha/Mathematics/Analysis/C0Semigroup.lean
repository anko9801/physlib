/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded strongly continuous semigroups, their generators and resolvents

A uniformly bounded strongly continuous semigroup is recovered from its generator through the
Laplace transform, which inverts `μ - A` for every `μ > 0`.

## i. Overview

A `C0Semigroup` on a real Banach space is a family of bounded operators `T t`, `t ≥ 0`, with
`T 0 = 1`, `T (s + t) = T s T t`, `t ↦ T t x` continuous and `‖T t‖ ≤ M`. Complex Banach
spaces are included as real ones. Every strongly continuous semigroup is exponentially
bounded, and rescaling `e^{-ω t} T t` reduces it to a bounded one, so we only treat those.

The generator `A` is the derivative of `t ↦ T t x` at `0⁺`, defined on the subspace where it
exists. For `μ > 0` the Laplace transform `R μ x = ∫₀^∞ e^{-μ t} T t x dt` converges, with
`‖R μ‖ ≤ M / μ`. Translating the integral by `h` gives
`T h (R μ x) = e^{μ h} (R μ x - ∫₀ʰ e^{-μ t} T t x dt)`, and differentiating at `h = 0`
shows that `R μ x` lies in the domain with `A (R μ x) = μ R μ x - x`. Since `T h` commutes
with `R μ`, also `R μ (A x) = μ R μ x - x` on the domain. So `R μ` is the two-sided inverse of
`μ - A`, and the resolvent identity `R μ - R ν = (ν - μ) R μ R ν` follows.

On the domain the orbit is differentiable from the right with derivative `T t (A x)`, and
`T t` preserves the domain and commutes with `A` there.

## ii. Key results

- `integrableOn_exp_smul_of_norm_le`, `norm_integral_exp_smul_le` : existence and bound of the
  Laplace transform of a function of exponential growth, shared by the evolution families.
- `C0Semigroup.resolvent_apply` : the resolvent is the Laplace transform of the semigroup.
- `C0Semigroup.norm_resolvent_le` : `‖R μ‖ ≤ M / μ`.
- `C0Semigroup.generator_resolvent` : `A (R μ x) = μ R μ x - x`.
- `C0Semigroup.resolvent_generator` : `R μ (A x) = μ R μ x - x` on the domain.
- `C0Semigroup.resolvent_sub` : the resolvent identity.
- `C0Semigroup.hasDerivWithinAt_apply` : the orbit of a domain vector solves `u' = A u`.

## iii. Table of contents

- A. Bounded strongly continuous semigroups
- B. The generator
- C. The Laplace transform
- D. The resolvent inverts `μ - A`

## iv. References

K.-J. Engel and R. Nagel, *One-parameter semigroups for linear evolution equations*,
Graduate Texts in Mathematics 194, Springer (2000), Chapter II.

A. Pazy, *Semigroups of linear operators and applications to partial differential equations*,
Applied Mathematical Sciences 44, Springer (1983), Chapter 1.
-/

public noncomputable section

open Filter Set MeasureTheory
open scoped Topology

/-! ## A. Bounded strongly continuous semigroups -/

/-- A uniformly bounded strongly continuous semigroup of bounded operators on a real normed
space. Only its values at `t ≥ 0` matter. -/
structure C0Semigroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The operator `T t`. -/
  toFun : ℝ → E →L[ℝ] E
  map_zero' : toFun 0 = 1
  map_add' : ∀ s t, 0 ≤ s → 0 ≤ t → toFun (s + t) = toFun s * toFun t
  continuousOn' : ∀ x, ContinuousOn (fun t => toFun t x) (Ici 0)
  /-- A uniform bound on the operators. -/
  bound : ℝ
  norm_le' : ∀ t, 0 ≤ t → ‖toFun t‖ ≤ bound

namespace C0Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : C0Semigroup E)

instance : CoeFun (C0Semigroup E) fun _ => ℝ → E →L[ℝ] E := ⟨toFun⟩

@[simp] lemma map_zero : T 0 = 1 := T.map_zero'

lemma map_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T (s + t) = T s * T t := T.map_add' s t hs ht

lemma map_add_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    T (s + t) x = T s (T t x) := by rw [T.map_add hs ht]; rfl

lemma commute {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Commute (T s) (T t) := by
  rw [Commute, SemiconjBy, ← T.map_add hs ht, ← T.map_add ht hs, add_comm]

lemma continuousOn_apply (x : E) : ContinuousOn (fun t => T t x) (Ici 0) := T.continuousOn' x

lemma norm_le {t : ℝ} (ht : 0 ≤ t) : ‖T t‖ ≤ T.bound := T.norm_le' t ht

lemma bound_nonneg : 0 ≤ T.bound := (norm_nonneg _).trans (T.norm_le le_rfl)

lemma norm_apply_le {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖T t x‖ ≤ T.bound * ‖x‖ :=
  ((T t).le_opNorm x).trans (by gcongr; exact T.norm_le ht)

/-! ## B. The generator -/

/-- The difference quotient `h⁻¹ (T h x - x)`. -/
def diffQuot (x : E) (h : ℝ) : E := h⁻¹ • (T h x - x)

lemma diffQuot_add (x x' : E) : T.diffQuot (x + x') = T.diffQuot x + T.diffQuot x' := by
  ext h
  simp only [diffQuot, Pi.add_apply, ContinuousLinearMap.map_add]
  rw [add_sub_add_comm, smul_add]

lemma diffQuot_smul (c : ℝ) (x : E) : T.diffQuot (c • x) = c • T.diffQuot x := by
  ext h
  simp only [diffQuot, Pi.smul_apply, ContinuousLinearMap.map_smul]
  rw [← smul_sub, smul_comm]

/-- The domain of the generator: the vectors whose orbit is differentiable at `0⁺`. -/
@[expose] def domain : Submodule ℝ E where
  carrier := {x | ∃ y, Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y)}
  add_mem' := by
    rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', by rw [T.diffQuot_add]; exact hy.add hy'⟩
  zero_mem' := ⟨0, by
    have : T.diffQuot 0 = 0 := by ext h; simp [diffQuot]
    rw [this]; exact tendsto_const_nhds⟩
  smul_mem' := by
    rintro c x ⟨y, hy⟩
    exact ⟨c • y, by rw [T.diffQuot_smul]; exact hy.const_smul c⟩

lemma mem_domain_of_tendsto {x y : E} (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y)) :
    x ∈ T.domain := ⟨y, h⟩

/-- The value of the generator, the right derivative of the orbit at `0`. -/
def generatorFun (x : E) : E := limUnder (𝓝[>] (0 : ℝ)) (T.diffQuot x)

lemma tendsto_generatorFun {x : E} (hx : x ∈ T.domain) :
    Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (T.generatorFun x)) :=
  tendsto_nhds_limUnder hx

lemma generatorFun_eq {x y : E} (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y)) :
    T.generatorFun x = y :=
  tendsto_nhds_unique (T.tendsto_generatorFun (T.mem_domain_of_tendsto h)) h

/-- The generator `A x = lim_{h → 0⁺} h⁻¹ (T h x - x)`, an unbounded operator. -/
@[expose] def generator : E →ₗ.[ℝ] E where
  domain := T.domain
  toFun :=
    { toFun := fun x => T.generatorFun x
      map_add' := fun x x' => T.generatorFun_eq (by
        rw [Submodule.coe_add, T.diffQuot_add]
        exact (T.tendsto_generatorFun x.2).add (T.tendsto_generatorFun x'.2))
      map_smul' := fun c x => T.generatorFun_eq (by
        rw [Submodule.coe_smul, T.diffQuot_smul]
        exact (T.tendsto_generatorFun x.2).const_smul c) }

@[simp] lemma generator_domain : T.generator.domain = T.domain := rfl

lemma generator_apply (x : T.domain) : T.generator x = T.generatorFun x := rfl

lemma tendsto_generator (x : T.domain) :
    Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 (T.generator x)) := T.tendsto_generatorFun x.2

lemma generator_eq {x : T.domain} {y : E} (h : Tendsto (T.diffQuot x) (𝓝[>] 0) (𝓝 y)) :
    T.generator x = y := T.generatorFun_eq h

/-- The semigroup preserves the domain of its generator. -/
lemma apply_mem_domain {t : ℝ} (ht : 0 ≤ t) (x : T.domain) : T t x ∈ T.domain := by
  refine T.mem_domain_of_tendsto (((T t).continuous.tendsto _).comp (T.tendsto_generator x)
    |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, diffQuot, map_smul, map_sub]
  rw [← T.map_add_apply ht hh.le, ← T.map_add_apply hh.le ht, add_comm]

/-- The semigroup commutes with its generator on the domain. -/
lemma generator_apply_apply {t : ℝ} (ht : 0 ≤ t) (x : T.domain) :
    T.generator ⟨T t x, T.apply_mem_domain ht x⟩ = T t (T.generator x) := by
  refine T.generator_eq (((T t).continuous.tendsto _).comp (T.tendsto_generator x)
    |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, diffQuot, map_smul, map_sub]
  rw [← T.map_add_apply ht hh.le, ← T.map_add_apply hh.le ht, add_comm]

/-- The orbit of a vector in the domain has right derivative `T t (A x)`. -/
lemma hasDerivWithinAt_apply {t : ℝ} (ht : 0 ≤ t) (x : T.domain) :
    HasDerivWithinAt (fun s => T s x) (T t (T.generator x)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)]
  have hsub : Tendsto (fun s => s - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right t).tendsto' t 0 (sub_self t)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs => sub_pos.2 hs)
  refine ((((T t).continuous.tendsto _).comp (T.tendsto_generator x)).comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have h0 : 0 ≤ s - t := (sub_pos.2 hs).le
  simp only [Function.comp_apply, diffQuot, map_smul, map_sub, slope_def_module]
  rw [← T.map_add_apply ht h0, add_sub_cancel]

/-! ## C. The Laplace transform -/

end C0Semigroup

lemma exp_mul_mul_exp_mul_eq (r ω t : ℝ) :
    Real.exp (-r * t) * Real.exp (ω * t) = Real.exp (-(r - ω) * t) := by
  rw [← Real.exp_add]; ring_nf

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function continuous on `[0, ∞)` of exponential growth rate `ω` has a Laplace transform at
every rate `r > ω`. -/
lemma integrableOn_exp_smul_of_norm_le {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {C ω r : ℝ}
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (ω * t)) (hr : ω < r) :
    IntegrableOn (fun t => Real.exp (-r * t) • f t) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hr)).const_mul C) ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hf.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-r * t) * ‖f t‖ ≤ Real.exp (-r * t) * (C * Real.exp (ω * t)) := by
          gcongr; exact hb t (le_of_lt ht)
      _ = C * Real.exp (-(r - ω) * t) := by rw [mul_left_comm, exp_mul_mul_exp_mul_eq]

/-- A function bounded by `M` on `(0, ∞)` has Laplace transform of norm at most `M / r`. -/
lemma norm_integral_exp_smul_le {r : ℝ} (hr : 0 < r) {f : ℝ → E} {M : ℝ}
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ M) :
    ‖∫ t in Ioi 0, Real.exp (-r * t) • f t‖ ≤ r⁻¹ * M := by
  have hexp : ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]; simp
  calc ‖∫ t in Ioi 0, Real.exp (-r * t) • f t‖ ≤ ∫ t in Ioi 0, Real.exp (-r * t) * M :=
        norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hr).mul_const M)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hf t ht) (Real.exp_pos _).le)
    _ = r⁻¹ * M := by rw [integral_mul_const, hexp]

end Generic

namespace C0Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : C0Semigroup E)


/-- The integrand `e^{-μ t} T t x` of the Laplace transform. -/
def laplaceIntegrand (μ : ℝ) (x : E) (t : ℝ) : E := Real.exp (-μ * t) • T t x

lemma continuousOn_laplaceIntegrand (μ : ℝ) (x : E) :
    ContinuousOn (T.laplaceIntegrand μ x) (Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
    (T.continuousOn_apply x)

lemma norm_laplaceIntegrand_le (μ : ℝ) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.laplaceIntegrand μ x t‖ ≤ Real.exp (-μ * t) * (T.bound * ‖x‖) := by
  rw [laplaceIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact T.norm_apply_le ht x

lemma integrableOn_laplaceIntegrand {μ : ℝ} (hμ : 0 < μ) (x : E) :
    IntegrableOn (T.laplaceIntegrand μ x) (Ioi 0) :=
  integrableOn_exp_smul_of_norm_le (ω := 0) (T.continuousOn_apply x)
    (fun t ht => by simpa using T.norm_apply_le ht x) hμ

lemma integral_exp_neg_mul_Ioi {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) = μ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hμ)]
  simp

lemma norm_integral_laplaceIntegrand_le {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ‖∫ t in Ioi 0, T.laplaceIntegrand μ x t‖ ≤ T.bound / μ * ‖x‖ :=
  (norm_integral_exp_smul_le hμ fun t ht => T.norm_apply_le ht.le x).trans_eq (by ring)

/-- The Laplace transform `∫₀^∞ e^{-μ t} T t dt` at a rate `μ > 0`. -/
def resolventOfPos {μ : ℝ} (hμ : 0 < μ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in Ioi 0, T.laplaceIntegrand μ x t
      map_add' := fun x y => by
        rw [← integral_add (T.integrableOn_laplaceIntegrand hμ x)
          (T.integrableOn_laplaceIntegrand hμ y)]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [laplaceIntegrand]
        rw [ContinuousLinearMap.map_add, smul_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [laplaceIntegrand, map_smul, smul_comm _ c] }
    (T.bound / μ) (T.norm_integral_laplaceIntegrand_le hμ)

/-- The resolvent `R μ = (μ - A)⁻¹`, the Laplace transform of the semigroup for `μ > 0`
(and `0` otherwise). -/
def resolvent (μ : ℝ) : E →L[ℝ] E := if hμ : 0 < μ then T.resolventOfPos hμ else 0

lemma resolvent_of_pos {μ : ℝ} (hμ : 0 < μ) : T.resolvent μ = T.resolventOfPos hμ := by
  simp only [resolvent, hμ, ↓reduceDIte]

lemma resolvent_apply {μ : ℝ} (hμ : 0 < μ) (x : E) :
    T.resolvent μ x = ∫ t in Ioi 0, Real.exp (-μ * t) • T t x := by
  simp only [resolvent, hμ, ↓reduceDIte]; rfl

lemma resolvent_apply' {μ : ℝ} (hμ : 0 < μ) (x : E) :
    T.resolvent μ x = ∫ t in Ioi 0, T.laplaceIntegrand μ x t := T.resolvent_apply hμ x

lemma norm_resolvent_le {μ : ℝ} (hμ : 0 < μ) : ‖T.resolvent μ‖ ≤ T.bound / μ := by
  simp only [resolvent, hμ, ↓reduceDIte]
  exact LinearMap.mkContinuous_norm_le _ (div_nonneg T.bound_nonneg hμ.le) _

variable [CompleteSpace E]

/-- The semigroup commutes with its resolvent. -/
lemma apply_resolvent {μ : ℝ} (hμ : 0 < μ) {h : ℝ} (hh : 0 ≤ h) (x : E) :
    T h (T.resolvent μ x) = T.resolvent μ (T h x) := by
  rw [T.resolvent_apply' hμ, T.resolvent_apply' hμ,
    ← (T h).integral_comp_comm (T.integrableOn_laplaceIntegrand hμ x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [laplaceIntegrand, map_smul]
  rw [← T.map_add_apply hh (le_of_lt ht), ← T.map_add_apply (le_of_lt ht) hh, add_comm]

/-- Translating the Laplace integral by `h`:
`T h (R μ x) = e^{μ h} (R μ x - ∫₀ʰ e^{-μ t} T t x dt)`. -/
lemma apply_resolvent_eq {μ : ℝ} (hμ : 0 < μ) {h : ℝ} (hh : 0 ≤ h) (x : E) :
    T h (T.resolvent μ x) = Real.exp (μ * h) •
      (T.resolvent μ x - ∫ t in (0 : ℝ)..h, T.laplaceIntegrand μ x t) := by
  have hint := T.integrableOn_laplaceIntegrand hμ x
  -- `T h (R μ x) = ∫_{t > 0} e^{-μ t} T (t + h) x = e^{μ h} ∫_{s > h} e^{-μ s} T s x`.
  have h1 : T h (T.resolvent μ x) =
      ∫ t in Ioi 0, Real.exp (μ * h) • T.laplaceIntegrand μ x (t + h) := by
    rw [T.resolvent_apply' hμ, ← (T h).integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [laplaceIntegrand, map_smul, smul_smul, ← Real.exp_add]
    rw [← T.map_add_apply hh (le_of_lt ht), add_comm h t]
    congr 2
    ring
  have h2 : ∫ t in Ioi 0, T.laplaceIntegrand μ x (t + h) =
      ∫ s in Ioi h, T.laplaceIntegrand μ x s := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    conv_rhs => rw [← integral_add_right_eq_self (μ := volume) _ h]
    congr 1
    ext t
    simp only [indicator, mem_Ioi, lt_add_iff_pos_left]
  have h3 : ∫ s in Ioi 0, T.laplaceIntegrand μ x s =
      (∫ s in (0 : ℝ)..h, T.laplaceIntegrand μ x s) + ∫ s in Ioi h, T.laplaceIntegrand μ x s := by
    rw [intervalIntegral.integral_of_le hh, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hh)), Ioc_union_Ioi_eq_Ioi hh]
  rw [h1, integral_smul, h2, T.resolvent_apply hμ]
  congr 1
  simp only [laplaceIntegrand] at h3 ⊢
  rw [h3]
  abel

/-! ## D. The resolvent inverts `μ - A` -/

lemma tendsto_diffQuot_resolvent {μ : ℝ} (hμ : 0 < μ) (x : E) :
    Tendsto (T.diffQuot (T.resolvent μ x)) (𝓝[>] 0) (𝓝 (μ • T.resolvent μ x - x)) := by
  set F := T.laplaceIntegrand μ x
  -- `(e^{μ h} - 1) / h → μ`.
  have hexp : HasDerivAt (fun h : ℝ => Real.exp (μ * h)) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul μ).exp
  have h1 : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (μ * h) - 1)) (𝓝[>] 0) (𝓝 μ) := by
    simpa [smul_eq_mul] using hexp.tendsto_slope_zero_right
  -- `h⁻¹ ∫₀ʰ e^{-μ t} T t x dt → x`.
  have hF0 : F 0 = x := by simp [F, laplaceIntegrand]
  have hFTC : HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, F t) (F 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (by simp)
      ((T.continuousOn_laplaceIntegrand μ x).mono Ioi_subset_Ici_self
        |>.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((T.continuousOn_laplaceIntegrand μ x 0 self_mem_Ici).mono Ioi_subset_Ici_self)
  have h2 : Tendsto (fun h : ℝ => h⁻¹ • ∫ t in (0 : ℝ)..h, F t) (𝓝[>] 0) (𝓝 x) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (hFTC.mono Ioi_subset_Ici_self)
    rw [hF0] at this
    refine this.congr fun h => ?_
    simp [slope_def_module]
  have h3 : Tendsto (fun h : ℝ => Real.exp (μ * h)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := (h1.smul_const (T.resolvent μ x)).sub (h3.smul h2)
  rw [one_smul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [diffQuot, T.apply_resolvent_eq hμ hh.le]
  module

lemma resolvent_mem_domain {μ : ℝ} (hμ : 0 < μ) (x : E) : T.resolvent μ x ∈ T.domain :=
  T.mem_domain_of_tendsto (T.tendsto_diffQuot_resolvent hμ x)

/-- `A (R μ x) = μ R μ x - x`: the resolvent is a right inverse of `μ - A`. -/
lemma generator_resolvent {μ : ℝ} (hμ : 0 < μ) (x : E) :
    T.generator ⟨T.resolvent μ x, T.resolvent_mem_domain hμ x⟩ = μ • T.resolvent μ x - x :=
  T.generator_eq (T.tendsto_diffQuot_resolvent hμ x)

/-- `R μ (A x) = μ R μ x - x` on the domain: the resolvent is a left inverse of `μ - A`. -/
lemma resolvent_generator {μ : ℝ} (hμ : 0 < μ) (x : T.domain) :
    T.resolvent μ (T.generator x) = μ • T.resolvent μ x - x := by
  refine tendsto_nhds_unique ((((T.resolvent μ).continuous.tendsto _).comp
    (T.tendsto_generator x)).congr' ?_) (T.tendsto_diffQuot_resolvent hμ x)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, diffQuot, map_smul, map_sub]
  rw [T.apply_resolvent hμ hh.le]

/-- The resolvent identity `R μ - R ν = (ν - μ) R μ R ν`. -/
lemma resolvent_sub {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    T.resolvent μ - T.resolvent ν = (ν - μ) • (T.resolvent μ * T.resolvent ν) := by
  ext x
  have h := T.resolvent_generator hμ ⟨_, T.resolvent_mem_domain hν x⟩
  erw [T.generator_resolvent hν, map_sub, map_smul] at h
  dsimp only at h
  change T.resolvent μ x - T.resolvent ν x = (ν - μ) • T.resolvent μ (T.resolvent ν x)
  linear_combination (norm := module) -h

/-- Resolvents at different rates commute. -/
lemma resolvent_commute {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    Commute (T.resolvent μ) (T.resolvent ν) := by
  have h1 := T.resolvent_sub hμ hν
  have h2 := T.resolvent_sub hν hμ
  rcases eq_or_ne μ ν with rfl | hne
  · exact Commute.refl _
  have : (ν - μ) • (T.resolvent μ * T.resolvent ν) = (ν - μ) • (T.resolvent ν * T.resolvent μ) := by
    rw [← h1, ← neg_sub μ ν, neg_smul, ← h2, neg_sub]
  exact smul_right_injective _ (sub_ne_zero.2 hne.symm) this

end C0Semigroup
