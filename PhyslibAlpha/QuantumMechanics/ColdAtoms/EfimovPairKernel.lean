/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Threshold expansion of a finite-range pair kernel

The first variation of the Yukawa kernel between potential weights is separable.

## i. Overview

With kinetic operator `-Δ`, the kernel of the free resolvent at `-κ²` is
`exp (-κ r) / (4πr)`. Multiplication by two copies of the potential weight
gives the kernel used in the pair Birman–Schwinger operator. We estimate its difference
from the threshold kernel and the first-order term in the square integral on the full
product of two three-dimensional position spaces. The same overlap controls the inverse-distance
tail of the unweighted zero-energy wave.

## ii. Key results

- `memLp_kernel` includes the diagonal singularity of the threshold kernel in the L² estimate.
- `threshold_remainder` bounds the squared kernel error after the rank-one correction.
- `threshold_form_slope` identifies the right derivative between arbitrary real L² test states.
- `negative_slope_iff_not_memLp` detects non-square-integrable tails by the threshold slope.

## iii. Table of contents

- A. Finite-range resolvent kernels
- B. Threshold matrix elements

## iv. References

- A. V. Sobolev, *The Efimov effect. Discrete spectrum asymptotics*, Comm. Math.
  Phys. 156 (1993), 101–126. https://doi.org/10.1007/BF02096734
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovPairKernel

open MeasureTheory Real Set Filter
open scoped Topology

/-- Relative position in a pair of three-dimensional particles. -/
abbrev Position := EuclideanSpace ℝ (Fin 3)

/-! ## A. Finite-range resolvent kernels -/

/-- Weighted three-dimensional Yukawa kernel multiplied by the fixed factor `4π`. -/
def kernel (v : Position → ℝ) (κ : ℝ) (p : Position × Position) : ℝ :=
  v p.1 * v p.2 * (exp (-(κ * dist p.1 p.2)) / dist p.1 p.2)

/-- Error in the threshold expansion, using the same normalization as `kernel`. -/
def remainder (v : Position → ℝ) (κ : ℝ) (p : Position × Position) : ℝ :=
  kernel v κ p - kernel v 0 p + κ * (v p.1 * v p.2)

private lemma measurable_factor (a : ℝ) : Measurable (fun p : Position × Position =>
    exp (-(a * dist p.1 p.2)) / dist p.1 p.2) :=
  (continuous_exp.comp ((continuous_const.mul (continuous_fst.dist continuous_snd)).neg)
    ).measurable.div (continuous_fst.dist continuous_snd).measurable

private lemma kernel_measurable {v : Position → ℝ} (hv : MemLp v 2 volume) (a : ℝ) :
    AEStronglyMeasurable (kernel v a) volume :=
  (hv.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd).mul
    (measurable_factor a).aestronglyMeasurable

private lemma integrable_truncated_inverse_square (r : ℝ) : Integrable
    ((Metric.ball (0 : Position) r).indicator (fun u => (‖u‖ ^ 2)⁻¹)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
  · filter_upwards with u
    simp [rpow_neg (norm_nonneg u)]
  · apply Measurable.aestronglyMeasurable
    fun_prop

/-- The two-body threshold kernel itself is square-integrable in three dimensions.
The singularity on the spatial diagonal is included. -/
lemma memLp_kernel {v : Position → ℝ} (hv : MemLp v 2 volume) {R M κ : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hb : ∀ x, |v x| ≤ M) (hk : 0 ≤ κ) :
    MemLp (kernel v κ) 2 volume := by
  let b := (Metric.ball (0 : Position) (2 * R + 1)).indicator (fun u => (‖u‖ ^ 2)⁻¹)
  have hmap := measurePreserving_prod_sub (volume : Measure Position) volume
  have hi := hmap.integrable_comp_of_integrable ((hv.integrable_sq.mul_prod
    (integrable_truncated_inverse_square (2 * R + 1))).const_mul (M ^ 2))
  apply (memLp_two_iff_integrable_sq_norm (kernel_measurable hv κ)).mpr
  refine hi.mono' ((kernel_measurable hv κ).norm.pow 2) (Eventually.of_forall fun p => ?_)
  change ‖‖kernel v κ p‖ ^ 2‖ ≤ M ^ 2 * (v p.1 ^ 2 * b (p.2 - p.1))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : v p.1 * v p.2 = 0
  · have hn : 0 ≤ b (p.2 - p.1) := indicator_nonneg (fun _ _ => by positivity) _
    simp only [kernel, hz, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hy := mul_ne_zero_iff.mp hz
  have hd : p.2 - p.1 ∈ Metric.ball (0 : Position) (2 * R + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_sub_le p.2 p.1, hs _ hy.1, hs _ hy.2]
  have he : exp (-(κ * dist p.1 p.2)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk dist_nonneg))
  have hM : v p.2 ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb p.2) 2
  change _ ≤ M ^ 2 * (v p.1 ^ 2 * (Metric.ball _ _).indicator _ _)
  rw [indicator_of_mem hd]
  simp only [kernel, Real.norm_eq_abs, sq_abs, mul_pow, div_pow]
  rw [dist_comm p.1 p.2, dist_eq_norm]
  rw [div_eq_mul_inv]
  calc
    _ ≤ v p.1 ^ 2 * M ^ 2 * (1 ^ 2 * (‖p.2 - p.1‖ ^ 2)⁻¹) := by
      gcongr
      simpa only [dist_comm p.1 p.2, dist_eq_norm] using he
    _ = _ := by ring

private lemma exp_remainder {t : ℝ} (ht : 0 ≤ t) :
    |exp (-t) - 1 + t| ≤ t ^ 2 := by
  rw [abs_of_nonneg (by linarith [add_one_le_exp (-t)])]
  have hu : exp (-t) * (1 + t) ≤ 1 := by
    rw [exp_neg, inv_mul_le_one₀ (exp_pos t)]
    linarith [add_one_le_exp t]
  have h := mul_nonneg ht (by linarith [add_one_le_exp (-t)] : 0 ≤ exp (-t) - 1 + t)
  nlinarith

private lemma off_diagonal : ∀ᵐ p : Position × Position, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
  apply Eventually.of_forall
  intro x
  rw [ae_iff]
  simp

private lemma pointwise_bound {v : Position → ℝ} {κ R : ℝ} (hk : 0 ≤ κ)
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) {p : Position × Position} (hp : p.1 ≠ p.2) :
    |remainder v κ p| ≤ (κ ^ 2 * (2 * R)) * |v p.1 * v p.2| := by
  by_cases hz : v p.1 * v p.2 = 0
  · simp [remainder, kernel, hz]
  have hd := dist_pos.mpr hp
  have hR : dist p.1 p.2 ≤ 2 * R := by
    have h := mul_ne_zero_iff.mp hz
    linarith [dist_le_norm_add_norm p.1 p.2, hs _ h.1, hs _ h.2]
  have he : remainder v κ p = (exp (-(κ * dist p.1 p.2)) - 1 + κ * dist p.1 p.2) /
      dist p.1 p.2 * (v p.1 * v p.2) := by
    simp [remainder, kernel]
    field_simp
  rw [he, abs_mul, abs_div, abs_of_pos hd]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ hd]
  calc
    _ ≤ (κ * dist p.1 p.2) ^ 2 := exp_remainder (mul_nonneg hk hd.le)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg κ) (mul_nonneg hd.le (sub_nonneg.mpr hR))]

/-- For a square-integrable potential weight supported in the radius-`R` ball, the squared
Hilbert–Schmidt kernel error is at most `(2Rκ²)² (∫ v²)²`. -/
lemma threshold_remainder {v : Position → ℝ} (hv : MemLp v 2 volume) {R κ : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hk : 0 ≤ κ) :
    Integrable (fun p => remainder v κ p ^ 2) ∧
      (∫ p, remainder v κ p ^ 2) ≤ (κ ^ 2 * (2 * R)) ^ 2 * (∫ x, v x ^ 2) ^ 2 := by
  let C := κ ^ 2 * (2 * R)
  have hw := (hv.integrable_sq.mul_prod hv.integrable_sq).const_mul (C ^ 2)
  have hb : ∀ᵐ p : Position × Position, remainder v κ p ^ 2 ≤
      C ^ 2 * (v p.1 ^ 2 * v p.2 ^ 2) := by
    filter_upwards [off_diagonal] with p hp
    have h := pointwise_bound hk hs hp
    calc
      _ = |remainder v κ p| ^ 2 := (sq_abs _).symm
      _ ≤ (C * |v p.1 * v p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp only [mul_pow, sq_abs]
  have hm : AEStronglyMeasurable (fun p : Position × Position => remainder v κ p ^ 2) volume := by
    unfold remainder kernel
    have hf := hv.aestronglyMeasurable.comp_fst (ν := (volume : Measure Position))
    have hg := hv.aestronglyMeasurable.comp_snd (μ := (volume : Measure Position))
    exact (((kernel_measurable hv κ).sub (kernel_measurable hv 0)).add
      ((hf.mul hg).const_mul κ)).pow 2
  have hi := hw.mono' hm (hb.mono fun p hp => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (remainder v κ p))] using hp)
  refine ⟨hi, (integral_mono_ae hi hw hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_mul (fun x => v x ^ 2) (fun x => v x ^ 2)]
  simp only [C, sq]

/-! ## B. Threshold matrix elements -/

/-- Matrix element of the weighted resolvent in the normalization of `kernel`. -/
def matrixElement (v g h : Position → ℝ) (κ : ℝ) : ℝ :=
  ∫ p : Position × Position, kernel v κ p * (g p.1 * h p.2)

private lemma test_memLp {g h : Position → ℝ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    MemLp (fun p : Position × Position => g p.1 * h p.2) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (hg.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using hg.norm.integrable_sq.mul_prod
    hh.norm.integrable_sq

/-- The error between any two L² tests is controlled by their overlaps with the absolute
potential weight. In particular the first correction vanishes for tests orthogonal to it. -/
lemma matrixElement_remainder {v g h : Position → ℝ} (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) {R M κ : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hb : ∀ x, |v x| ≤ M) (hk : 0 ≤ κ) :
    |matrixElement v g h κ - matrixElement v g h 0 +
      κ * ((∫ x, v x * g x) * ∫ y, v y * h y)| ≤
      κ ^ 2 * (2 * R) * ((∫ x, |v x * g x|) * ∫ y, |v y * h y|) := by
  let T := fun p : Position × Position => g p.1 * h p.2
  let Q := fun p : Position × Position => (v p.1 * g p.1) * (v p.2 * h p.2)
  have hi (a : ℝ) (ha : 0 ≤ a) : Integrable (fun p => kernel v a p * T p) :=
    (memLp_kernel hv hs hb ha).integrable_mul (test_memLp hg hh)
  have hQ : Integrable Q := (hv.integrable_mul hg).mul_prod (hv.integrable_mul hh)
  have hB := ((hv.integrable_mul hg).abs.mul_prod (hv.integrable_mul hh).abs).const_mul
    (κ ^ 2 * (2 * R))
  unfold matrixElement
  rw [← integral_prod_mul (fun x => v x * g x) (fun y => v y * h y),
    ← integral_prod_mul (fun x => |v x * g x|) (fun y => |v y * h y|), ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hi κ hk) (hi 0 le_rfl)]
  erw [← integral_add ((hi κ hk).sub (hi 0 le_rfl)) (hQ.const_mul κ)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (((hi κ hk).sub (hi 0 le_rfl)).add (hQ.const_mul κ)).abs hB
  filter_upwards [off_diagonal] with p hp
  change |kernel v κ p * T p - kernel v 0 p * T p + κ * Q p| ≤ _
  rw [show kernel v κ p * T p - kernel v 0 p * T p + κ * Q p = remainder v κ p * T p by
    dsimp [remainder, T, Q]; ring, abs_mul]
  apply (mul_le_mul_of_nonneg_right (pointwise_bound hk hs hp) (abs_nonneg (T p))).trans_eq
  simp only [T, Pi.mul_apply, abs_mul]
  ring

/-- Right threshold slope of the weighted pair resolvent between arbitrary real L² tests.
Taking both tests equal to a normalized threshold state gives minus its squared overlap
with the potential weight, in the normalization with the factor `4π` removed. -/
lemma threshold_form_slope {v g h : Position → ℝ} (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) {R M : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hb : ∀ x, |v x| ≤ M) :
    Tendsto (fun κ => (matrixElement v g h κ - matrixElement v g h 0) / κ) (𝓝[>] 0)
      (𝓝 (-((∫ x, v x * g x) * ∫ y, v y * h y))) := by
  let a := (∫ x, v x * g x) * ∫ y, v y * h y
  let b := (2 * R) * ((∫ x, |v x * g x|) * ∫ y, |v y * h y|)
  have hlim : Tendsto (fun κ : ℝ => κ * b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin] with κ (hk : 0 < κ)
  change |(matrixElement v g h κ - matrixElement v g h 0) / κ - -a| ≤ κ * b
  have he (z : ℝ) : z / κ - -a = (z + κ * a) / κ := by field_simp; ring
  rw [he, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  simpa only [a, b, mul_comm, mul_left_comm, mul_assoc, pow_two] using
    matrixElement_remainder hv hg hh hs hb hk.le

/-- The zero-energy Newton potential of a pair source, with the same normalization as
the weighted resolvent kernel. -/
def newtonPotential (f : Position → ℝ) (x : Position) : ℝ := ∫ y, f y / dist x y

private lemma far_ratio {R : ℝ} {x y : Position} (hR : 0 ≤ R) (hx : 2 * R < ‖x‖)
    (hy : ‖y‖ ≤ R) : |‖x‖ / dist x y - 1| ≤ 2 * R / ‖x‖ := by
  have h₁ := dist_triangle x y 0
  simp only [dist_zero_right] at h₁
  have h₂ := dist_le_norm_add_norm x y
  have hx' : 0 < ‖x‖ := by linarith
  have hd : 0 < dist x y := by linarith
  rw [div_sub_one hd.ne', abs_div, abs_of_pos hd, div_le_div_iff₀ hd hx']
  have ha : |‖x‖ - dist x y| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := mul_nonneg hR (show 0 ≤ 2 * dist x y - ‖x‖ by linarith)
  exact (mul_le_mul_of_nonneg_right ha hx'.le).trans (by linarith)

/-- Outside twice the range, the monopole coefficient of a compact pair source is
its integral, with a uniform error in every direction. -/
lemma newton_far_field {f : Position → ℝ} (hf : Integrable f) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) {x : Position} (hx : 2 * R < ‖x‖) :
    |‖x‖ * newtonPotential f x - ∫ y, f y| ≤ (2 * R / ‖x‖) * ∫ y, |f y| := by
  let g := fun y => ‖x‖ * (f y / dist x y) - f y
  let c := 2 * R / ‖x‖
  have hb (y) : |g y| ≤ c * |f y| := by
    by_cases hy : f y = 0
    · simp [g, hy]
    rw [show g y = (‖x‖ / dist x y - 1) * f y by dsimp [g]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (far_ratio hR hx (hs y hy)) (abs_nonneg _)
  have hm : AEStronglyMeasurable (fun y => (dist x y)⁻¹) volume :=
    (continuous_const.dist continuous_id).measurable.inv.aestronglyMeasurable
  have hg : AEStronglyMeasurable g volume := by
    simpa only [g, Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv] using!
      (((hf.aestronglyMeasurable.mul hm).const_mul ‖x‖).sub hf.aestronglyMeasurable)
  have hi : Integrable g := (hf.abs.const_mul c).mono' hg (.of_forall hb)
  have he : ‖x‖ * newtonPotential f x - ∫ y, f y = ∫ y, g y := by
    have hsum : Integrable (fun y => ‖x‖ * (f y / dist x y)) := by
      simpa [g, Pi.add_def] using hi.add hf
    rw [newtonPotential, ← integral_const_mul, ← integral_sub hsum hf]
  rw [he, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono hi.abs (hf.abs.const_mul c) hb)

/-- The overlap determining the threshold slope is exactly the coefficient of the
inverse-distance tail of the associated zero-energy wave. -/
lemma tendsto_newton_coefficient {v g : Position → ℝ} (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ y, v y ≠ 0 → ‖y‖ ≤ R)
    {ι : Type*} {l : Filter ι} {x : ι → Position} (hx : Tendsto (fun i => ‖x i‖) l atTop) :
    Tendsto (fun i => ‖x i‖ * newtonPotential (fun y => v y * g y) (x i)) l
      (𝓝 (∫ y, v y * g y)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ?_
    (g := fun i => (2 * R / ‖x i‖) * ∫ y, |v y * g y|)
  · filter_upwards [hx.eventually_gt_atTop (2 * R)] with i hi
    exact newton_far_field (hv.integrable_mul hg) hR
      (fun y hy => hs y (mul_ne_zero_iff.mp hy).1) hi
  · simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using
      ((tendsto_inv_atTop_zero.comp hx).const_mul (2 * R)).mul_const (∫ y, |v y * g y|)

private lemma exterior_power {D s : ℝ} (hD : 0 < D) :
    IntegrableOn (fun x : Position => ‖x‖ ^ s) {x | D < ‖x‖} ↔ s < -3 := by
  let f := (Ioi D).indicator (fun r : ℝ => r ^ s)
  have hm : MeasurableSet {x : Position | D < ‖x‖} := measurableSet_lt measurable_const
    continuous_norm.measurable
  have he : ({x : Position | D < ‖x‖} : Set Position).indicator (fun x => ‖x‖ ^ s) =
      fun x => f ‖x‖ := by
    funext x
    by_cases h : D < ‖x‖ <;> simp [f, Set.indicator, h]
  rw [← integrable_indicator_iff hm, he, integrable_fun_norm_addHaar (volume : Measure Position)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, show 3 - 1 = 2 by decide, smul_eq_mul]
  have hrad : EqOn (fun r : ℝ => r ^ 2 * f r)
      ((Ioi D).indicator (fun r => r ^ (2 + s))) (Ioi 0) := by
    intro r hr
    by_cases h : r ∈ Ioi D
    · simp [f, indicator_of_mem h, Real.rpow_add (mem_Ioi.mp hr)]
    · simp [f, indicator_of_notMem h]
  rw [integrableOn_congr_fun hrad measurableSet_Ioi, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hD.le)]
  change IntegrableOn (fun r : ℝ => r ^ (2 + s)) (Ioi D) ↔ _
  rw [integrableOn_Ioi_rpow_iff hD]
  constructor <;> intro h <;> linarith

private lemma exterior_inverse_memLp {D : ℝ} (hD : 0 < D) (k : ℕ) :
    MemLp (fun x : Position => (‖x‖ ^ k)⁻¹) 2 (volume.restrict {x | D < ‖x‖}) ↔
      -(2 * (k : ℝ)) < -3 := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have he (x : Position) : ‖(‖x‖ ^ k)⁻¹‖ ^ 2 = ‖x‖ ^ (-(2 * (k : ℝ))) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_mul (norm_nonneg _)]
    simp [← inv_pow, ← pow_mul, Nat.mul_comm]
  simp_rw [he]
  exact exterior_power hD

private lemma measurable_newton {f : Position → ℝ} (hf : Integrable f) :
    AEStronglyMeasurable (newtonPotential f) volume := by
  have hm : AEStronglyMeasurable (fun p : Position × Position => f p.2 * (dist p.1 p.2)⁻¹)
      (volume.prod volume) := hf.aestronglyMeasurable.comp_snd.mul
    (continuous_fst.dist continuous_snd).measurable.inv.aestronglyMeasurable
  simpa only [newtonPotential, div_eq_mul_inv] using! hm.integral_prod_right'

/-- The exterior zero-energy wave is square integrable exactly when the monopole vanishes.
This distinguishes an inverse-distance resonance tail from an exterior L² solution. -/
lemma newton_exterior_memLp_iff {f : Position → ℝ} (hf : Integrable f) {R D : ℝ} (hR : 0 ≤ R)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (hD : 2 * R < D) :
    MemLp (newtonPotential f) 2 (volume.restrict {x | D < ‖x‖}) ↔ ∫ y, f y = 0 := by
  have hD' : 0 < D := by linarith
  let μ := volume.restrict {x : Position | D < ‖x‖}
  let a := ∫ y, f y
  let w := fun x : Position => a * ‖x‖⁻¹
  have hw : AEStronglyMeasurable w μ := (continuous_norm.measurable.inv.const_mul a
    ).aestronglyMeasurable
  have hrem : MemLp (newtonPotential f - w) 2 μ := by
    have hi := ((exterior_inverse_memLp hD' 2).2 (by norm_num)).const_mul (2 * R * ∫ y, |f y|)
    refine hi.mono' ((measurable_newton hf).restrict.sub hw) ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_norm.measurable)]
      with x (hx : D < ‖x‖)
    have hx' : 0 < ‖x‖ := hD'.trans hx
    have hb := newton_far_field hf hR hs (hD.trans hx)
    change |newtonPotential f x - a * ‖x‖⁻¹| ≤ (2 * R * ∫ y, |f y|) * (‖x‖ ^ 2)⁻¹
    rw [show newtonPotential f x - a * ‖x‖⁻¹ = (‖x‖ * newtonPotential f x - a) / ‖x‖ by
      field_simp, abs_div, abs_of_pos hx', div_le_iff₀ hx']
    exact hb.trans_eq (by field_simp)
  constructor
  · intro h
    by_contra hn
    have hdiff := h.sub hrem
    have hw' : MemLp w 2 μ := by simpa only [sub_sub_cancel] using hdiff
    have hi := hw'.const_mul a⁻¹
    have hone : MemLp (fun x : Position => (‖x‖ ^ 1)⁻¹) 2 μ := by
      simpa only [w, ← mul_assoc, inv_mul_cancel₀ (show a ≠ 0 from hn), one_mul, pow_one] using hi
    have := (exterior_inverse_memLp hD' 1).1 hone
    norm_num at this
  · intro ha
    simpa [w, a, ha, Pi.sub_def] using! hrem

private lemma newton_bdd {f : Position → ℝ} (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    ∃ B, ∀ x, |newtonPotential f x| ≤ B := by
  let b := (Metric.ball (0 : Position) 1).indicator (fun z => (‖z‖ ^ 2)⁻¹)
  have hb : Integrable b := integrable_truncated_inverse_square 1
  refine ⟨((∫ y, f y ^ 2) + ∫ y, |f y|) + ∫ z, b z, fun x => ?_⟩
  have hi : Integrable (fun y => b (x - y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hb
  have hm := (h₂.integrable_sq.add hf.abs).add hi
  have hbound (y) : |f y / dist x y| ≤ (f y ^ 2 + |f y|) + b (x - y) := by
    by_cases h : dist x y < 1
    · have hz : x - y ∈ Metric.ball (0 : Position) 1 := by simpa [dist_eq_norm] using h
      rw [show b (x - y) = (‖x - y‖ ^ 2)⁻¹ from indicator_of_mem hz _, dist_eq_norm,
        abs_div, abs_of_nonneg (norm_nonneg _), div_eq_mul_inv, ← inv_pow]
      nlinarith [sq_nonneg (|f y| - ‖x - y‖⁻¹), sq_abs (f y), abs_nonneg (f y)]
    · have hz : x - y ∉ Metric.ball (0 : Position) 1 := by simpa [dist_eq_norm] using h
      rw [show b (x - y) = 0 from indicator_of_notMem hz _, abs_div, abs_of_nonneg dist_nonneg]
      apply (div_le_self (abs_nonneg _) (le_of_not_gt h)).trans
      linarith [sq_nonneg (f y)]
  have hmeas : AEStronglyMeasurable (fun y => f y / dist x y) volume := by
    simpa only [div_eq_mul_inv, Pi.mul_apply] using! hf.aestronglyMeasurable.mul
      (continuous_const.dist continuous_id).measurable.inv.aestronglyMeasurable
  have hfi := hm.mono' hmeas (.of_forall hbound)
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono hfi.abs hm hbound).trans_eq (by
    erw [integral_add (h₂.integrable_sq.add hf.abs) hi, integral_add h₂.integrable_sq hf.abs,
      integral_sub_left_eq_self b volume x])

/-- The Newton wave of a compact source in L¹ and L² belongs to L² on the whole of
three-space exactly when the integral of its source vanishes. -/
lemma newton_memLp_iff {f : Position → ℝ} (hf : Integrable f) (h₂ : MemLp f 2 volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) :
    MemLp (newtonPotential f) 2 volume ↔ ∫ y, f y = 0 := by
  let D := 2 * R + 1
  let s := Metric.closedBall (0 : Position) D
  have hc : sᶜ = {x : Position | D < ‖x‖} := by ext x; simp [s, Metric.mem_closedBall]
  obtain ⟨B, hB⟩ := newton_bdd hf h₂
  let : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : MemLp (newtonPotential f) 2 (volume.restrict s) :=
    MemLp.of_bound (measurable_newton hf).restrict B (.of_forall hB)
  conv_lhs =>
    rw [← Measure.restrict_add_restrict_compl (μ := volume) (s := s) measurableSet_closedBall,
      memLp_add_measure, and_iff_right hi, hc]
  exact newton_exterior_memLp_iff (D := D) hf hR hs (lt_add_one _)

/-- A pair state has strictly negative diagonal threshold slope if and only if its
zero-energy wave fails to belong to L² on three-space. -/
lemma negative_slope_iff_not_memLp {v g : Position → ℝ} (hv : MemLp v 2 volume)
    (hg : MemLp g 2 volume) {R M : ℝ} (hR : 0 ≤ R)
    (hs : ∀ y, v y ≠ 0 → ‖y‖ ≤ R) (hb : ∀ y, |v y| ≤ M) :
    (∃ c < 0, Tendsto (fun κ => (matrixElement v g g κ - matrixElement v g g 0) / κ)
      (𝓝[>] 0) (𝓝 c)) ↔
      ¬ MemLp (newtonPotential (fun x => v x * g x)) 2 volume := by
  have he := threshold_form_slope hv hg hg hs hb
  have h₂ : MemLp (fun x => v x * g x) 2 volume := by
    refine (hg.const_mul M).of_le (hv.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self M)) (norm_nonneg _)
  rw [newton_memLp_iff (f := fun y => v y * g y) (hv.integrable_mul hg) h₂ hR
    (fun y hy => hs y (mul_ne_zero_iff.mp hy).1)]
  constructor
  · rintro ⟨c, hc, hlim⟩ hz
    rw [tendsto_nhds_unique hlim he, hz] at hc
    norm_num at hc
  · intro hn
    exact ⟨_, neg_lt_zero.mpr (mul_self_pos.mpr hn), he⟩

end ColdAtoms.EfimovPairKernel
