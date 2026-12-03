/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.L2Space
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution

/-!
# The Riesz–Thorin interpolation theorem between `L¹ → L^∞` and `L² → L²`

An operator bounded on `L²` with norm `A₁` and from `L¹` to `L^∞` with norm `A₀` satisfies
`|∫ T φ · g| ≤ A₀^{1-θ} A₁^θ ‖φ‖_{p'} ‖g‖_{p'}` for `p > 2`, `θ = 2/p`, and simple `φ, g`.

## i. Overview

This is the complex interpolation method of Riesz and Thorin. For simple `φ` and `g` with
`‖φ‖_{p'} = ‖g‖_{p'} = 1`, set `φ_z = |φ|^{p'(1 - z/2)} sgn φ` and the same for `g`. The function
`F(z) = ∫ T φ_z · g_z` is a finite sum of exponentials of `z`, hence entire and bounded on the
strip `0 ≤ Re z ≤ 1`. On `Re z = 0`, `|φ_z| = |φ|^{p'}` and the `L¹ → L^∞` bound gives
`|F| ≤ A₀`. On `Re z = 1`, `|φ_z|² = |φ|^{p'}` and the `L²` bound gives `|F| ≤ A₁`.
Hadamard's three lines theorem at `z = θ`, where `φ_θ = φ` and `g_θ = g`, gives the claim.

## ii. Key results

- `RieszThorin.norm_integral_le` : the interpolated bilinear bound.

## iii. Table of contents

- A. Signed complex powers
- B. Simple functions as sums of indicators
- C. The interpolating function
- D. The interpolation inequality

## iv. References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton (1971), Chapter V, Theorem 1.3.
-/

@[expose] public noncomputable section

namespace RieszThorin

open MeasureTheory Complex

/-! ## A. Signed complex powers -/

/-- The signed power `|c|^w sgn c`, with value `0` at `c = 0`. -/
def powSgn (w c : ℂ) : ℂ := if c = 0 then 0 else ((‖c‖ : ℝ) : ℂ) ^ w * (c / (‖c‖ : ℂ))

@[simp] lemma powSgn_zero (w : ℂ) : powSgn w 0 = 0 := by simp [powSgn]

lemma powSgn_one (c : ℂ) : powSgn 1 c = c := by
  unfold powSgn
  split_ifs with hc
  · exact hc.symm
  · have h : (‖c‖ : ℂ) ≠ 0 := by simpa using hc
    rw [Complex.cpow_one]
    field_simp

lemma norm_powSgn (w c : ℂ) : ‖powSgn w c‖ = if c = 0 then 0 else ‖c‖ ^ w.re := by
  unfold powSgn
  split_ifs with hc
  · simp
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]

lemma differentiable_powSgn (c : ℂ) : Differentiable ℂ fun w => powSgn w c := by
  unfold powSgn
  split_ifs with hc
  · exact differentiable_const _
  · have hpos : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by simpa using hc
    exact ((differentiable_id.const_cpow (Or.inl hpos))).mul_const _

lemma norm_powSgn_le {w c : ℂ} {a b : ℝ} (hw : w.re ∈ Set.Icc a b) :
    ‖powSgn w c‖ ≤ ‖c‖ ^ a + ‖c‖ ^ b := by
  rw [norm_powSgn]
  split_ifs with hc
  · positivity
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rcases le_total ‖c‖ 1 with h | h
    · exact (Real.rpow_le_rpow_of_exponent_ge hpos h hw.1).trans (le_add_of_nonneg_right
        (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h hw.2).trans (le_add_of_nonneg_left
        (by positivity))

/-! ## B. Simple functions as sums of indicators -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The nonzero values of a simple function. -/
def values (φ : SimpleFunc X ℂ) : Finset ℂ := φ.range.filter (· ≠ 0)

/-- The indicator of a level set of an integrable simple function, as an element of `L²`. -/
def level (μ : Measure X) (φ : SimpleFunc X ℂ) (c : ℂ) : Lp ℂ 2 μ :=
  if h : μ (φ ⁻¹' {c}) ≠ ⊤ then indicatorConstLp 2 (φ.measurableSet_fiber c) h 1 else 0

lemma measure_fiber_ne_top {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {c : ℂ} (hc : c ∈ values φ) :
    μ (φ ⁻¹' {c}) ≠ ⊤ :=
  (SimpleFunc.integrable_iff.1 hφ c (Finset.mem_filter.1 hc).2).ne

lemma level_ae {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {c : ℂ} (hc : c ∈ values φ) :
    ⇑(level μ φ c) =ᵐ[μ] (φ ⁻¹' {c}).indicator fun _ => (1 : ℂ) := by
  unfold level
  split_ifs with h
  · exact indicatorConstLp_coeFn
  · exact absurd (measure_fiber_ne_top hφ hc) h

lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (u : ι → Lp ℂ 2 μ) :
    ⇑(∑ i ∈ s, u i) =ᵐ[μ] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂]

/-- The `L²` element `Σ_c κ(c) 1_{φ = c}` over the nonzero values `c` of `φ`. -/
def compose (μ : Measure X) (φ : SimpleFunc X ℂ) (κ : ℂ → ℂ) : Lp ℂ 2 μ :=
  ∑ c ∈ values φ, κ c • level μ φ c

/-- `compose φ κ` represents `κ ∘ φ` when `κ 0 = 0`. -/
lemma compose_ae {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {κ : ℂ → ℂ} (hκ : κ 0 = 0) :
    ⇑(compose μ φ κ) =ᵐ[μ] fun x => κ (φ x) := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ c : values φ, level μ φ c x = (φ ⁻¹' {(c : ℂ)}).indicator
      (fun _ => 1) x := ae_all_iff.2 fun c => level_ae hφ c.2
  filter_upwards [coeFn_finset_sum (values φ) (fun c => κ c • level μ φ c), hall,
    ae_all_iff.2 fun c : values φ => Lp.coeFn_smul (κ c) (level μ φ c)] with x h₁ h₂ h₃
  change ⇑(∑ i ∈ values φ, κ i • level μ φ i) x = _
  rw [h₁]
  have hterm : ∀ c ∈ values φ, (κ c • level μ φ c) x =
      if φ x = c then κ c else 0 := fun c hc => by
    rw [h₃ ⟨c, hc⟩, Pi.smul_apply, h₂ ⟨c, hc⟩, smul_eq_mul]
    by_cases h : φ x = c <;> simp [Set.indicator, h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : φ x = 0 := by
      by_contra h0
      exact h (Finset.mem_filter.2 ⟨φ.mem_range_self x, h0⟩)
    rw [this, hκ]

/-! ## C. The interpolating function -/

/-- The exponent `q (1 - z/2)`, which is `q` on `Re z = 0`, `q/2` on `Re z = 1` and `1` at
`z = 2 - 2/q`. -/
def expo (q : ℝ) (z : ℂ) : ℂ := q * (1 - z / 2)

lemma expo_re (q : ℝ) (z : ℂ) : (expo q z).re = q * (1 - z.re / 2) := by
  simp [expo, Complex.mul_re]

private lemma integrable_mul_L2 (u v : Lp ℂ 2 μ) : Integrable (fun x => u x * v x) μ :=
  (Lp.memLp u).integrable_mul (Lp.memLp v)

/-- The pairing `∫ T φ_z · g_z`. -/
def interp (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (q : ℝ) (φ g : SimpleFunc X ℂ) (z : ℂ) : ℂ :=
  ∫ x, T (compose μ φ (powSgn (expo q z))) x * compose μ g (powSgn (expo q z)) x ∂μ

private lemma T_compose_ae (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : SimpleFunc X ℂ) (κ : ℂ → ℂ) :
    ⇑(T (compose μ φ κ)) =ᵐ[μ] fun x => ∑ c ∈ values φ, κ c * T (level μ φ c) x := by
  have h : T (compose μ φ κ) = ∑ c ∈ values φ, κ c • T (level μ φ c) := by
    simp [compose, map_sum, map_smul]
  rw [h]
  filter_upwards [coeFn_finset_sum (values φ) (fun c => κ c • T (level μ φ c)),
    ae_all_iff.2 fun c : values φ => Lp.coeFn_smul (κ c) (T (level μ φ c))] with x h₁ h₂
  rw [h₁]
  exact Finset.sum_congr rfl fun c hc => by rw [h₂ ⟨c, hc⟩]; rfl

private lemma compose_sum_ae (φ : SimpleFunc X ℂ) (κ : ℂ → ℂ) :
    ⇑(compose μ φ κ) =ᵐ[μ] fun x => ∑ c ∈ values φ, κ c * level μ φ c x := by
  filter_upwards [coeFn_finset_sum (values φ) (fun c => κ c • level μ φ c),
    ae_all_iff.2 fun c : values φ => Lp.coeFn_smul (κ c) (level μ φ c)] with x h₁ h₂
  change ⇑(∑ c ∈ values φ, κ c • level μ φ c) x = _
  rw [h₁]
  exact Finset.sum_congr rfl fun c hc => by rw [h₂ ⟨c, hc⟩]; rfl

/-- The interpolating function is a finite sum of exponentials. -/
lemma interp_eq_sum (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (q : ℝ) (φ g : SimpleFunc X ℂ) (z : ℂ) :
    interp T q φ g z = ∑ c ∈ values φ, ∑ d ∈ values g, powSgn (expo q z) c *
      powSgn (expo q z) d * ∫ x, T (level μ φ c) x * level μ g d x ∂μ := by
  rw [interp]
  calc ∫ x, T (compose μ φ (powSgn (expo q z))) x * compose μ g (powSgn (expo q z)) x ∂μ
      = ∫ x, ∑ c ∈ values φ, ∑ d ∈ values g, powSgn (expo q z) c * powSgn (expo q z) d *
          (T (level μ φ c) x * level μ g d x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [T_compose_ae T φ (powSgn (expo q z)),
          compose_sum_ae g (powSgn (expo q z))] with x h₁ h₂
        rw [h₁, h₂, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring
    _ = _ := by
        rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
          (integrable_mul_L2 _ _).const_mul _]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_finsetSum _ fun d _ => (integrable_mul_L2 _ _).const_mul _]
        exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _

lemma differentiable_interp (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (q : ℝ) (φ g : SimpleFunc X ℂ) :
    Differentiable ℂ (interp T q φ g) := by
  have hexpo : Differentiable ℂ (expo q) := by unfold expo; fun_prop
  have h : interp T q φ g = fun z => ∑ c ∈ values φ, ∑ d ∈ values g, powSgn (expo q z) c *
      powSgn (expo q z) d * ∫ x, T (level μ φ c) x * level μ g d x ∂μ :=
    funext (interp_eq_sum T q φ g)
  rw [h]
  refine Differentiable.fun_sum fun c _ => Differentiable.fun_sum fun d _ => ?_
  exact (((differentiable_powSgn c).comp hexpo).mul
    ((differentiable_powSgn d).comp hexpo)).mul_const _

/-! ## D. The interpolation inequality -/

lemma integrable_norm_rpow {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => ‖φ x‖ ^ s) μ := by
  have hm : MemLp φ (ENNReal.ofReal s) μ :=
    (SimpleFunc.memLp_iff_integrable (by simpa using hs) ENNReal.ofReal_ne_top).2 hφ
  simpa [ENNReal.toReal_ofReal hs.le] using
    hm.integrable_norm_rpow (by simpa using hs) ENNReal.ofReal_ne_top

lemma norm_compose_ae {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {w : ℂ} (hw : 0 < w.re) :
    ∀ᵐ x ∂μ, ‖compose μ φ (powSgn w) x‖ = ‖φ x‖ ^ w.re := by
  filter_upwards [compose_ae hφ (powSgn_zero w)] with x hx
  rw [hx, norm_powSgn]
  split_ifs with h
  · rw [h, norm_zero, Real.zero_rpow hw.ne']
  · rfl

private lemma integrable_compose {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {w : ℂ}
    (hw : 0 < w.re) : Integrable (compose μ φ (powSgn w)) μ :=
  (integrable_norm_rpow hφ hw).mono' (Lp.aestronglyMeasurable _)
    ((norm_compose_ae hφ hw).mono fun _ hx => hx.le)

private lemma integral_norm_compose {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {w : ℂ}
    (hw : 0 < w.re) : ∫ x, ‖compose μ φ (powSgn w) x‖ ∂μ = ∫ x, ‖φ x‖ ^ w.re ∂μ :=
  integral_congr_ae (norm_compose_ae hφ hw)

private lemma norm_compose_sq {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {w : ℂ}
    (hw : 0 < w.re) : ‖compose μ φ (powSgn w)‖ ^ 2 = ∫ x, ‖φ x‖ ^ (2 * w.re) ∂μ := by
  rw [L2.norm_sq_eq_integral]
  refine integral_congr_ae ((norm_compose_ae hφ hw).mono fun x hx => ?_)
  show ‖compose μ φ (powSgn w) x‖ ^ 2 = ‖φ x‖ ^ (2 * w.re)
  rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  ring_nf

/-- The Cauchy–Schwarz inequality for the pairing of two `L²` functions. -/
lemma integral_norm_mul_le (u v : Lp ℂ 2 μ) : ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (u : X → ℂ) (ENNReal.ofReal 2) μ := by simpa using Lp.memLp u
  have hv : MemLp (v : X → ℂ) (ENNReal.ofReal 2) μ := by simpa using Lp.memLp v
  have hroot (h : Lp ℂ 2 μ) : (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖h‖ := by
    simp only [Real.rpow_two, ← L2.norm_sq_eq_integral, one_div]
    rw [show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (norm_nonneg h) two_ne_zero
  simpa only [hroot] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu hv

variable {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {A₀ A₁ q : ℝ}

/-- The bound on the line `Re z = 0`, from the `L¹ → L^∞` estimate. -/
private lemma norm_interp_left
    (hT₁ : ∀ u : Lp ℂ 2 μ, Integrable u μ → ∀ᵐ x ∂μ, ‖T u x‖ ≤ A₀ * ∫ y, ‖u y‖ ∂μ) (hq : 0 < q)
    {φ g : SimpleFunc X ℂ} (hφ : Integrable φ μ) (hg : Integrable g μ)
    (hφ1 : ∫ x, ‖φ x‖ ^ q ∂μ = 1) (hg1 : ∫ x, ‖g x‖ ^ q ∂μ = 1) {z : ℂ} (hz : z.re = 0) :
    ‖interp T q φ g z‖ ≤ A₀ := by
  have hw : (expo q z).re = q := by rw [expo_re, hz]; ring
  have hw0 : 0 < (expo q z).re := by rw [hw]; exact hq
  have hb := hT₁ _ (integrable_compose hφ hw0)
  rw [integral_norm_compose hφ hw0, hw, hφ1, mul_one] at hb
  calc ‖interp T q φ g z‖
      ≤ ∫ x, ‖T (compose μ φ (powSgn (expo q z))) x‖ *
          ‖compose μ g (powSgn (expo q z)) x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul]
    _ ≤ ∫ x, A₀ * ‖compose μ g (powSgn (expo q z)) x‖ ∂μ := by
        refine integral_mono_ae ?_ ((integrable_compose hg hw0).norm.const_mul _) ?_
        · exact (integrable_mul_L2 _ _).norm.congr (ae_of_all _ fun x => norm_mul _ _)
        · filter_upwards [hb] with x hx
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = A₀ := by rw [integral_const_mul, integral_norm_compose hg hw0, hw, hg1, mul_one]

/-- The bound on the line `Re z = 1`, from the `L²` estimate. -/
private lemma norm_interp_right (hT₂ : ∀ u, ‖T u‖ ≤ A₁ * ‖u‖) (hq : 0 < q)
    {φ g : SimpleFunc X ℂ} (hφ : Integrable φ μ) (hg : Integrable g μ)
    (hφ1 : ∫ x, ‖φ x‖ ^ q ∂μ = 1) (hg1 : ∫ x, ‖g x‖ ^ q ∂μ = 1) {z : ℂ} (hz : z.re = 1) :
    ‖interp T q φ g z‖ ≤ A₁ := by
  have hw : (expo q z).re = q / 2 := by rw [expo_re, hz]; ring
  have hw0 : 0 < (expo q z).re := by rw [hw]; positivity
  have hn (ψ : SimpleFunc X ℂ) (hψ : Integrable ψ μ) (hψ1 : ∫ x, ‖ψ x‖ ^ q ∂μ = 1) :
      ‖compose μ ψ (powSgn (expo q z))‖ = 1 := by
    have h := norm_compose_sq hψ hw0
    rw [hw, show 2 * (q / 2) = q by ring, hψ1] at h
    nlinarith [norm_nonneg (compose μ ψ (powSgn (expo q z)))]
  calc ‖interp T q φ g z‖
      ≤ ∫ x, ‖T (compose μ φ (powSgn (expo q z))) x‖ *
          ‖compose μ g (powSgn (expo q z)) x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul]
    _ ≤ ‖T (compose μ φ (powSgn (expo q z)))‖ * ‖compose μ g (powSgn (expo q z))‖ :=
        integral_norm_mul_le _ _
    _ ≤ A₁ * 1 * 1 := by
        rw [hn g hg hg1, mul_one, mul_one]
        exact (hT₂ _).trans_eq (by rw [hn φ hφ hφ1, mul_one])
    _ = A₁ := by ring

private lemma bddAbove_interp (hq : 0 < q) (φ g : SimpleFunc X ℂ) :
    BddAbove ((norm ∘ interp T q φ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  refine ⟨∑ c ∈ values φ, ∑ d ∈ values g, (‖c‖ ^ (q / 2) + ‖c‖ ^ q) *
    (‖d‖ ^ (q / 2) + ‖d‖ ^ q) * ‖∫ x, T (level μ φ c) x * level μ g d x ∂μ‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hre : (expo q z).re ∈ Set.Icc (q / 2) q := by
    rw [expo_re]
    obtain ⟨h0, h1⟩ := hz
    constructor <;> nlinarith
  simp only [Function.comp_apply, interp_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun d _ => ?_))
  rw [norm_mul, norm_mul]
  gcongr
  · exact norm_powSgn_le hre
  · exact norm_powSgn_le hre

private lemma compose_one_ae {φ : SimpleFunc X ℂ} (hφ : Integrable φ μ) {w : ℂ} (hw : w = 1) :
    ⇑(compose μ φ (powSgn w)) =ᵐ[μ] φ := by
  filter_upwards [compose_ae hφ (powSgn_zero w)] with x hx
  rw [hx, hw, powSgn_one]

/-- **The Riesz–Thorin interpolation theorem** between `L¹ → L^∞` with norm `A₀` and
`L² → L²` with norm `A₁`, in bilinear form: for `1 < q < 2`, `θ = 2 - 2/q` and simple `φ, g`
with `∫ |φ|^q = ∫ |g|^q = 1`, `|∫ T φ · g| ≤ A₀^{1-θ} A₁^θ`. -/
theorem norm_integral_le
    (hT₁ : ∀ u : Lp ℂ 2 μ, Integrable u μ → ∀ᵐ x ∂μ, ‖T u x‖ ≤ A₀ * ∫ y, ‖u y‖ ∂μ)
    (hT₂ : ∀ u, ‖T u‖ ≤ A₁ * ‖u‖) (hq1 : 1 < q) (hq2 : q < 2)
    {φ g : SimpleFunc X ℂ} (hφ : Integrable φ μ) (hg : Integrable g μ) (hφ2 : MemLp φ 2 μ)
    (hφ1 : ∫ x, ‖φ x‖ ^ q ∂μ = 1) (hg1 : ∫ x, ‖g x‖ ^ q ∂μ = 1) :
    ‖∫ x, T (hφ2.toLp φ) x * g x ∂μ‖ ≤ A₀ ^ (1 - (2 - 2 / q)) * A₁ ^ (2 - 2 / q) := by
  have hq : 0 < q := by linarith
  set θ : ℝ := 2 - 2 / q
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · simp only [θ, sub_nonneg]; rw [div_le_iff₀ hq]; linarith
    · simp only [θ]
      have : 1 ≤ 2 / q := by rw [le_div_iff₀ hq]; linarith
      linarith
  have hexpo : expo q (θ : ℂ) = 1 := by
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [expo, θ]
    push_cast
    field_simp
    ring_nf
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    (interp T q φ g) (z := (θ : ℂ)) (by simpa [Complex.HadamardThreeLines.verticalClosedStrip]
      using hθ) (differentiable_interp T q φ g).diffContOnCl (bddAbove_interp hq φ g)
    (fun z hz => norm_interp_left hT₁ hq hφ hg hφ1 hg1 hz)
    (fun z hz => norm_interp_right hT₂ hq hφ hg hφ1 hg1 hz)
  have hval : interp T q φ g (θ : ℂ) = ∫ x, T (hφ2.toLp φ) x * g x ∂μ := by
    have hΦ : compose μ φ (powSgn (expo q (θ : ℂ))) = hφ2.toLp φ :=
      Lp.ext ((compose_one_ae hφ hexpo).trans hφ2.coeFn_toLp.symm)
    rw [interp, hΦ]
    refine integral_congr_ae ?_
    filter_upwards [compose_one_ae hg hexpo] with x hx
    rw [hx]
  rw [hval] at h3
  simpa using h3

end RieszThorin
