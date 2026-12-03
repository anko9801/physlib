/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Hardy–Littlewood–Sobolev inequality on the line

For `1 < P < 2` and `γ = 2 - 2/P`,
`∫∫ f(x) |x - y|^{-γ} h(y) dx dy ≤ C ‖f‖_P ‖h‖_P` for nonnegative `f` and `h`.

## i. Overview

The proof follows Lieb and Loss. A bathtub estimate bounds the integral of the kernel over a
set `B` by `C |B|^{1-γ}`, uniformly in the base point. Writing `f` and `h` through their level
sets, the double integral becomes `∫∫ J(a, b) da db`, where `J(a, b)` is the double integral of
the kernel against the level sets `{f > a}` and `{h > b}`. The bathtub estimate gives
`J ≤ C |{f > a}| |{h > b}|^{1-γ}`, and symmetrically. Splitting according to `b < a` or
`a ≤ b`, Hölder's inequality in the level variable and the layer cake formula
`∫ |{f > a}| a^{P-1} da = ‖f‖_P^P / P` give the bound.

## ii. Key results

- `HLS.lintegral_kernel_le` : the bathtub estimate for the kernel.
- `HLS.lintegral_eq_pairing` : the double integral as an integral over level sets.
- `HLS.lintegral_rpow_le` : Hölder's inequality in the level variable.
- `HLS.lintegral_le` : the Hardy–Littlewood–Sobolev inequality in level-set form.

## iii. Table of contents

- A. The bathtub estimate
- B. Level sets
- C. Hölder's inequality in the level variable
- D. The inequality

## iv. References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Theorem 4.3.
-/

@[expose] public noncomputable section

namespace HLS

open MeasureTheory Set
open scoped ENNReal

variable {γ : ℝ}

/-! ## A. The bathtub estimate -/

/-- The Riesz kernel `|x - y|^{-γ}` on the line. -/
def kernel (γ : ℝ) (x y : ℝ) : ℝ := |x - y| ^ (-γ)

lemma kernel_nonneg (x y : ℝ) : 0 ≤ kernel γ x y := Real.rpow_nonneg (abs_nonneg _) _

lemma measurable_kernel (x : ℝ) : Measurable (kernel γ x) := by
  unfold kernel
  fun_prop

/-- The superlevel sets of the kernel are intervals of length `2 t^{-1/γ}`. -/
lemma volume_kernel_gt_le (hγ : 0 < γ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    volume {y | t < kernel γ x y} ≤ ENNReal.ofReal (2 * t ^ (-1 / γ)) := by
  set r := t ^ (-1 / γ)
  have hsub : {y | t < kernel γ x y} ⊆ Ioo (x - r) (x + r) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, kernel] at hy
    have hpos : 0 < |x - y| := by
      by_contra h0
      have : |x - y| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
      rw [this, Real.zero_rpow (by linarith)] at hy
      linarith
    have hlt : |x - y| < r := by
      have h1 : (|x - y| ^ (-γ)) ^ (-1 / γ) = |x - y| := by
        rw [← Real.rpow_mul hpos.le]
        field_simp
        simp
      rw [← h1]
      exact Real.rpow_lt_rpow_of_neg ht hy (by
        have : 0 < 1 / γ := by positivity
        linarith [show -1 / γ = -(1 / γ) by ring])
    rw [abs_sub_lt_iff] at hlt
    constructor <;> linarith
  calc volume {y | t < kernel γ x y} ≤ volume (Ioo (x - r) (x + r)) := measure_mono hsub
    _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Ioo]; ring_nf

/-- The real-variable computation behind the bathtub estimate. -/
lemma bathtub_value (hγ0 : 0 < γ) (hγ1 : γ < 1) {W : ℝ} (hW : 0 < W) :
    W * (2 / W) ^ γ + 2 * ((2 / W) ^ γ) ^ (1 - 1 / γ) / (1 / γ - 1) =
      2 ^ γ / (1 - γ) * W ^ (1 - γ) := by
  have h2W : 0 < 2 / W := by positivity
  have hpow : ((2 / W) ^ γ) ^ (1 - 1 / γ) = (2 / W) ^ (γ - 1) := by
    rw [← Real.rpow_mul h2W.le]
    congr 1
    field_simp
  have hd : (2 / W) ^ γ = 2 ^ γ * W ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) hW.le, Real.rpow_neg hW.le, div_eq_mul_inv]
  have hd' : (2 / W) ^ (γ - 1) = 2 ^ γ / 2 * W ^ (1 - γ) := by
    rw [Real.div_rpow (by norm_num) hW.le, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, div_eq_mul_inv (2 ^ γ / 2), ← Real.rpow_neg hW.le,
      show -(γ - 1) = 1 - γ by ring]
  have hW1 : W * W ^ (-γ) = W ^ (1 - γ) := by
    rw [show 1 - γ = 1 + -γ by ring, Real.rpow_add hW, Real.rpow_one]
  rw [hpow, hd, hd']
  have hne : 1 / γ - 1 ≠ 0 := by
    have : 1 < 1 / γ := by rw [lt_div_iff₀ hγ0]; linarith
    linarith
  have hne' : 1 - γ ≠ 0 := by linarith
  field_simp
  rw [← hW1]
  ring

/-- **The bathtub estimate.** The integral of the kernel over a set `B` of finite measure is at
most `2^γ / (1 - γ) · |B|^{1-γ}`, uniformly in the base point. -/
lemma lintegral_kernel_le (hγ0 : 0 < γ) (hγ1 : γ < 1) {B : Set ℝ} (hBfin : volume B ≠ ⊤)
    (x : ℝ) :
    ∫⁻ y in B, ENNReal.ofReal (kernel γ x y) ≤
      ENNReal.ofReal (2 ^ γ / (1 - γ) * (volume B).toReal ^ (1 - γ)) := by
  set W := (volume B).toReal
  have hWB : volume B = ENNReal.ofReal W := (ENNReal.ofReal_toReal hBfin).symm
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun y => kernel_nonneg x y)
    (measurable_kernel x).aemeasurable]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (volume.restrict B) {y | t < kernel γ x y} ≤
      min (ENNReal.ofReal W) (ENNReal.ofReal (2 * t ^ (-1 / γ))) := fun t ht =>
    le_min ((measure_mono (subset_univ _)).trans ((Measure.restrict_apply_univ B).trans hWB).le)
      ((Measure.restrict_apply_le _ _).trans (volume_kernel_gt_le hγ0 x ht))
  rcases (ENNReal.toReal_nonneg (a := volume B)).lt_or_eq with hW | hW
  · set t₀ := (2 / W) ^ γ
    have ht₀ : 0 < t₀ := by positivity
    have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-1 / γ)) (Ioi t₀) := by
      refine (integrableOn_Ioi_rpow_of_lt ?_ ht₀).const_mul 2
      have : 1 < 1 / γ := by rw [lt_div_iff₀ hγ0]; linarith
      linarith [show -1 / γ = -(1 / γ) by ring]
    calc ∫⁻ t in Ioi 0, (volume.restrict B) {y | t < kernel γ x y}
        ≤ ∫⁻ t in Ioi 0, min (ENNReal.ofReal W) (ENNReal.ofReal (2 * t ^ (-1 / γ))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = (∫⁻ t in Ioc 0 t₀, min (ENNReal.ofReal W) (ENNReal.ofReal (2 * t ^ (-1 / γ)))) +
            ∫⁻ t in Ioi t₀, min (ENNReal.ofReal W) (ENNReal.ofReal (2 * t ^ (-1 / γ))) := by
          rw [← Ioc_union_Ioi_eq_Ioi ht₀.le, lintegral_union measurableSet_Ioi
            Ioc_disjoint_Ioi_same]
      _ ≤ (∫⁻ _ in Ioc 0 t₀, ENNReal.ofReal W) +
            ∫⁻ t in Ioi t₀, ENNReal.ofReal (2 * t ^ (-1 / γ)) :=
          add_le_add (lintegral_mono fun _ => min_le_left _ _)
            (lintegral_mono fun _ => min_le_right _ _)
      _ = ENNReal.ofReal (W * t₀ + 2 * t₀ ^ (1 - 1 / γ) / (1 / γ - 1)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ofReal_integral_eq_lintegral_ofReal hint
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
                have : 0 < t := ht₀.trans ht
                positivity),
            integral_const_mul, integral_Ioi_rpow_of_lt (by
              have : 1 < 1 / γ := by rw [lt_div_iff₀ hγ0]; linarith
              linarith [show -1 / γ = -(1 / γ) by ring]) ht₀,
            ← ENNReal.ofReal_mul hW.le, ← ENNReal.ofReal_add (by positivity)]
          · congr 1
            have h1 : -1 / γ + 1 = 1 - 1 / γ := by ring
            have hg : 1 < 1 / γ := by rw [lt_div_iff₀ hγ0]; linarith
            have hne : 1 - 1 / γ ≠ 0 := by linarith
            have hne2 : 1 / γ - 1 ≠ 0 := by linarith
            rw [h1]
            generalize t₀ ^ (1 - 1 / γ) = P
            rw [show 1 / γ - 1 = -(1 - 1 / γ) by ring, div_neg]
            ring
          · have hpos : 0 < 1 / γ - 1 := by
              have : 1 < 1 / γ := by rw [lt_div_iff₀ hγ0]; linarith
              linarith
            have : -1 / γ + 1 = -(1 / γ - 1) := by ring
            rw [this]
            have h3 : 0 ≤ t₀ ^ (-(1 / γ - 1)) := Real.rpow_nonneg ht₀.le _
            have h4 : -(t₀ ^ (-(1 / γ - 1))) / -(1 / γ - 1) =
                t₀ ^ (-(1 / γ - 1)) / (1 / γ - 1) := by
              rw [neg_div_neg_eq]
            rw [h4]
            positivity
      _ = _ := by rw [bathtub_value hγ0 hγ1 hW]
  · have hzero : ∀ t ∈ Ioi (0 : ℝ), (volume.restrict B) {y | t < kernel γ x y} = 0 := fun t ht =>
      le_antisymm ((hpt t ht).trans (min_le_left _ _) |>.trans (by
        show ENNReal.ofReal (volume B).toReal ≤ 0
        rw [← hW]
        simp)) zero_le
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
    exact zero_le

/-! ## B. Level sets -/

lemma measurable_kernel' (γ : ℝ) : Measurable fun p : ℝ × ℝ => kernel γ p.1 p.2 := by
  unfold kernel
  fun_prop

lemma kernel_symm (x y : ℝ) : kernel γ x y = kernel γ y x := by
  rw [kernel, kernel, abs_sub_comm]

/-- A nonnegative number as the measure of its level interval: `t = ∫_0^∞ 1{a < t} da`. -/
lemma ofReal_eq_lintegral (t : ℝ) :
    ENNReal.ofReal t = ∫⁻ a in Ioi 0, (Iio t).indicator 1 a := by
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

variable {f h : ℝ → ℝ}

/-- The double integral of the kernel against two sets. -/
def pairing (γ : ℝ) (A B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (kernel γ x y)

lemma pairing_le (hγ0 : 0 < γ) (hγ1 : γ < 1) {A B : Set ℝ} (hB : volume B ≠ ⊤) :
    pairing γ A B ≤ volume A * ENNReal.ofReal (2 ^ γ / (1 - γ) * (volume B).toReal ^ (1 - γ)) := by
  calc pairing γ A B ≤ ∫⁻ _ in A, ENNReal.ofReal (2 ^ γ / (1 - γ) * (volume B).toReal ^ (1 - γ)) :=
        lintegral_mono fun x => lintegral_kernel_le hγ0 hγ1 hB x
    _ = _ := by rw [setLIntegral_const, mul_comm]

lemma pairing_comm (A B : Set ℝ) : pairing γ A B = pairing γ B A := by
  unfold pairing
  rw [lintegral_lintegral_swap ((measurable_kernel' γ).ennreal_ofReal.aemeasurable)]
  simp only [kernel_symm]

/-- The layer cake formula against a density: `∫ f g = ∫_0^∞ ∫_{f > a} g da`. -/
lemma lintegral_ofReal_mul (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (f x) * g x = ∫⁻ a in Ioi 0, ∫⁻ x in {x | a < f x}, g x := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) * g x =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(volume.withDensity g) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hf.ennreal_ofReal]
    exact lintegral_congr fun x => mul_comm _ _
  rw [h1, lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf0) hf.aemeasurable]
  exact lintegral_congr fun a => withDensity_apply g (measurableSet_lt measurable_const hf)

/-- The kernel integrated over a superlevel set of `f`. -/
def levelKernel (γ : ℝ) (f : ℝ → ℝ) (a y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, if a < f x then ENNReal.ofReal (kernel γ x y) else 0

lemma measurable_levelKernel (hf : Measurable f) :
    Measurable fun q : ℝ × ℝ => levelKernel γ f q.1 q.2 := by
  have hK := (measurable_kernel' γ).ennreal_ofReal
  refine Measurable.lintegral_prod_right' (f := fun r : (ℝ × ℝ) × ℝ =>
    if r.1.1 < f r.2 then ENNReal.ofReal (kernel γ r.2 r.1.2) else 0) ?_
  exact Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
    (hf.comp measurable_snd)) (hK.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))) measurable_const

lemma setLIntegral_eq_levelKernel (hf : Measurable f) (a y : ℝ) :
    ∫⁻ x in {x | a < f x}, ENNReal.ofReal (kernel γ x y) = levelKernel γ f a y := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf)]
  rfl

/-- The level-set form of the double integral. -/
lemma lintegral_eq_pairing (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hh : Measurable h)
    (hh0 : ∀ y, 0 ≤ h y) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (kernel γ x y) * ENNReal.ofReal (h y) =
      ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, pairing γ {x | a < f x} {y | b < h y} := by
  have hK := (measurable_kernel' γ).ennreal_ofReal
  have hΨ := measurable_levelKernel (γ := γ) hf
  have hKy : ∀ y, Measurable fun x => ENNReal.ofReal (kernel γ x y) := fun y =>
    hK.comp (measurable_id.prodMk measurable_const)
  have hΨa : ∀ y, Measurable fun a => levelKernel γ f a y := fun y =>
    hΨ.comp (measurable_id.prodMk measurable_const)
  have hΨy : ∀ a, Measurable fun y => levelKernel γ f a y := fun a =>
    hΨ.comp (measurable_const.prodMk measurable_id)
  have hy : ∀ y, ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (kernel γ x y) =
      ∫⁻ a in Ioi 0, levelKernel γ f a y := fun y => by
    rw [lintegral_ofReal_mul hf hf0 (hKy y)]
    exact lintegral_congr fun a => setLIntegral_eq_levelKernel hf a y
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (kernel γ x y) * ENNReal.ofReal (h y)
      = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (kernel γ x y) *
          ENNReal.ofReal (h y) :=
        lintegral_lintegral_swap (((hf.comp measurable_fst).ennreal_ofReal.mul hK).mul
          (hh.comp measurable_snd).ennreal_ofReal).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (h y) * ∫⁻ a in Ioi 0, levelKernel γ f a y := by
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun x => ENNReal.ofReal (f x) * ENNReal.ofReal (kernel γ x y) :=
          hf.ennreal_ofReal.mul (hKy y)
        rw [lintegral_mul_const _ hm, hy, mul_comm]
    _ = ∫⁻ y, ∫⁻ a in Ioi 0, ENNReal.ofReal (h y) * levelKernel γ f a y := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (hΨa y)]
    _ = ∫⁻ a in Ioi 0, ∫⁻ y, ENNReal.ofReal (h y) * levelKernel γ f a y :=
        lintegral_lintegral_swap (((hh.comp measurable_fst).ennreal_ofReal).mul
          (hΨ.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ∫⁻ y in {y | b < h y}, levelKernel γ f a y := by
        refine lintegral_congr fun a => ?_
        exact lintegral_ofReal_mul hh hh0 (hΨy a)
    _ = _ := by
        refine lintegral_congr fun a => lintegral_congr fun b => ?_
        rw [pairing_comm]
        unfold pairing
        refine lintegral_congr fun y => ?_
        rw [← setLIntegral_eq_levelKernel hf]
        simp only [kernel_symm]

/-! ## C. Hölder's inequality in the level variable -/

lemma lintegral_Ioo_rpow {e a : ℝ} (he : e < 1) (ha : 0 < a) :
    ∫⁻ b in Ioo 0 a, ENNReal.ofReal (b ^ (-e)) = ENNReal.ofReal (a ^ (1 - e) / (1 - e)) := by
  have hr : -1 < -e := by linarith
  have hint : IntegrableOn (fun b : ℝ => b ^ (-e)) (Ioo 0 a) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) hr).1
    exact h.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo
    fun b hb => Real.rpow_nonneg hb.1.le _), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith), sub_zero, show -e + 1 = 1 - e by ring]

/-- **Hölder's inequality in the level variable.** With `σ = 2/P - 1`,
`∫_0^a w^σ ≤ (P/2)^{σ-1} a^{P-1} (∫_0^∞ w(b) b^{P-1} db)^σ`. -/
lemma lintegral_rpow_le {w : ℝ → ℝ≥0∞} (hw : Measurable w) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ b in Ioo 0 a, w b ^ (2 / P - 1) ≤
      ENNReal.ofReal ((a ^ (P / 2) / (P / 2)) ^ (2 - 2 / P)) *
        (∫⁻ b in Ioi 0, w b * ENNReal.ofReal (b ^ (P - 1))) ^ (2 / P - 1) := by
  set σ := 2 / P - 1
  have hP0 : 0 < P := by linarith
  have hσ0 : 0 < σ := by simp only [σ]; rw [sub_pos, lt_div_iff₀ hP0]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hP0]; linarith
  have h1σ : 0 < 1 - σ := by linarith
  have hpq : Real.HolderConjugate (1 / σ) (1 / (1 - σ)) := by
    refine ⟨?_, ?_, ?_⟩
    all_goals first
      | exact div_pos one_pos hσ0
      | exact div_pos one_pos h1σ
      | (simp only [one_div, inv_inv]; ring)
  set e := (P - 1) * σ / (1 - σ)
  have he : e = (2 - P) / 2 := by
    have hσ' : σ = (2 - P) / P := by simp only [σ]; field_simp
    have h1σ' : 1 - σ = 2 * (P - 1) / P := by rw [hσ']; field_simp; ring
    have h1 : P - 1 ≠ 0 := by linarith
    simp only [e]
    rw [h1σ', hσ']
    field_simp
  have hmeasF : Measurable fun b => (w b * ENNReal.ofReal (b ^ (P - 1))) ^ σ := by fun_prop
  have hmeasG : Measurable fun b : ℝ => ENNReal.ofReal (b ^ (-((P - 1) * σ))) := by fun_prop
  have hFG : ∀ b ∈ Ioo (0 : ℝ) a, w b ^ σ = ((fun b => (w b * ENNReal.ofReal (b ^ (P - 1))) ^ σ) *
      fun b : ℝ => ENNReal.ofReal (b ^ (-((P - 1) * σ)))) b := fun b hb => by
    have hb := hb.1
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hσ0.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hb.le,
      ← Real.rpow_add hb, show (P - 1) * σ + -((P - 1) * σ) = 0 by ring, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one]
  calc ∫⁻ b in Ioo 0 a, w b ^ σ
      = ∫⁻ b in Ioo 0 a, ((fun b => (w b * ENNReal.ofReal (b ^ (P - 1))) ^ σ) *
          fun b : ℝ => ENNReal.ofReal (b ^ (-((P - 1) * σ)))) b :=
        setLIntegral_congr_fun measurableSet_Ioo hFG
    _ ≤ (∫⁻ b in Ioo 0 a, ((w b * ENNReal.ofReal (b ^ (P - 1))) ^ σ) ^ (1 / σ)) ^ (1 / (1 / σ)) *
          (∫⁻ b in Ioo 0 a, (ENNReal.ofReal (b ^ (-((P - 1) * σ)))) ^ (1 / (1 - σ))) ^
            (1 / (1 / (1 - σ))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hmeasF.aemeasurable hmeasG.aemeasurable
    _ ≤ (∫⁻ b in Ioi 0, w b * ENNReal.ofReal (b ^ (P - 1))) ^ σ *
          ENNReal.ofReal ((a ^ (P / 2) / (P / 2)) ^ (2 - 2 / P)) := by
        gcongr
        · rw [show (1 : ℝ) / (1 / σ) = σ by field_simp]
          refine ENNReal.rpow_le_rpow ?_ hσ0.le
          refine (lintegral_mono fun b => ?_).trans (lintegral_mono_set Ioo_subset_Ioi_self)
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hσ0.ne', ENNReal.rpow_one]
        · refine le_of_eq ?_
          have hG : ∀ b ∈ Ioo (0 : ℝ) a, (ENNReal.ofReal (b ^ (-((P - 1) * σ)))) ^ (1 / (1 - σ)) =
              ENNReal.ofReal (b ^ (-e)) := fun b hb => by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hb.1 _), ← Real.rpow_mul hb.1.le]
            congr 2
            simp only [e]
            ring
          rw [setLIntegral_congr_fun measurableSet_Ioo hG,
            lintegral_Ioo_rpow (by rw [he]; linarith) ha,
            he, show (1 : ℝ) / (1 / (1 - σ)) = 1 - σ by field_simp,
            ENNReal.ofReal_rpow_of_nonneg (by
              have : 0 < 1 - (2 - P) / 2 := by linarith
              positivity) h1σ.le]
          congr 2
          · rw [show 1 - (2 - P) / 2 = P / 2 by ring]
          · simp only [σ]; ring
    _ = _ := mul_comm _ _

/-! ## D. The inequality -/

/-- The distribution function `a ↦ |{f > a}|`. -/
def distribution (f : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ := volume {x | a < f x}

lemma antitone_distribution : Antitone (distribution f) := fun _ _ hab =>
  measure_mono fun _ hx => lt_of_le_of_lt hab hx

/-- The bathtub bound for the pairing of two sets, in extended reals. -/
lemma pairing_le' (hγ0 : 0 < γ) (hγ1 : γ < 1) (A B : Set ℝ) :
    pairing γ A B ≤ ENNReal.ofReal (2 ^ γ / (1 - γ)) * volume A * volume B ^ (1 - γ) := by
  by_cases hB : volume B = ⊤
  · by_cases hA : volume A = 0
    · rw [pairing, Measure.restrict_eq_zero.2 hA, lintegral_zero_measure]
      exact zero_le
    · rw [hB, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top (mul_ne_zero (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact div_pos (by positivity) (by linarith)) hA)]
      exact le_top
  · refine (pairing_le hγ0 hγ1 hB).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith)),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
      ENNReal.ofReal_toReal hB]
    ring

/-- The weighted level integral `∫_0^∞ |{f > a}| a^{P-1} da = ‖f‖_P^P / P`. -/
def levelNorm (P : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioi 0, distribution f a * ENNReal.ofReal (a ^ (P - 1))

lemma levelNorm_eq (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {P : ℝ} (hP : 0 < P) :
    ∫⁻ x, ENNReal.ofReal (f x ^ P) = ENNReal.ofReal P * levelNorm P f :=
  lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ hf0) hf.aemeasurable hP

private lemma holder_const {P a : ℝ} (hP : 0 < P) (ha : 0 < a) :
    ENNReal.ofReal ((a ^ (P / 2) / (P / 2)) ^ (2 - 2 / P)) =
      ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) * ENNReal.ofReal (a ^ (P - 1)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), Real.div_rpow (by positivity)
    (by positivity), ← Real.rpow_mul ha.le, Real.rpow_neg (by positivity), div_eq_mul_inv,
    mul_comm]
  congr 3
  field_simp

/-- Exchanging the order of integration over the region `0 < a ≤ b`. -/
lemma lintegral_triangle_swap {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ a in Ioi 0, ∫⁻ b in Ici a, F a b = ∫⁻ b in Ioi 0, ∫⁻ a in Ioc 0 b, F a b := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  set G : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2}.indicator fun p => F p.1 p.2
  have hG : Measurable G := hF.indicator hS
  have hL : ∫⁻ a in Ioi 0, ∫⁻ b in Ici a, F a b = ∫⁻ a, ∫⁻ b, G (a, b) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun a => ?_
    by_cases ha : 0 < a
    · simp only [Set.indicator, mem_Ioi, ha, ite_true]
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun b => ?_
      by_cases hb : a ≤ b <;> simp [G, Set.indicator, ha, hb]
    · have : ∀ b, G (a, b) = 0 := fun b => by simp [G, ha]
      simp [Set.indicator, ha, this]
  have hR : ∫⁻ b in Ioi 0, ∫⁻ a in Ioc 0 b, F a b = ∫⁻ b, ∫⁻ a, G (a, b) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun b => ?_
    by_cases hb : 0 < b
    · simp only [Set.indicator, mem_Ioi, hb, ite_true]
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun a => ?_
      by_cases ha : 0 < a ∧ a ≤ b
      · simp [G, Set.indicator, ha, mem_Ioc]
      · simp [G, Set.indicator, mem_Ioc, ha]
    · have : ∀ a, G (a, b) = 0 := fun a => by
        have hn : ¬ (0 < a ∧ a ≤ b) := fun h => hb (h.1.trans_le h.2)
        simp [G, hn]
      simp [Set.indicator, hb, this]
  rw [hL, hR]
  exact lintegral_lintegral_swap (f := fun a b => G (a, b)) (by exact hG.aemeasurable)

/-- **The Hardy–Littlewood–Sobolev inequality on the line**, in level-set form:
`∫∫ f(x) |x - y|^{-γ} h(y) ≤ C (N_f N_h^σ + N_h N_f^σ)` with `γ = 2 - 2/P`, `σ = 2/P - 1` and
`N_f = ∫_0^∞ |{f > a}| a^{P-1} da`. -/
theorem lintegral_le (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hh : Measurable h)
    (hh0 : ∀ y, 0 ≤ h y) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (kernel (2 - 2 / P) x y) *
        ENNReal.ofReal (h y) ≤
      ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
        ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
          (levelNorm P f * levelNorm P h ^ (2 / P - 1) +
            levelNorm P h * levelNorm P f ^ (2 / P - 1)) := by
  set γ := 2 - 2 / P
  have hP0 : 0 < P := by linarith
  have hγ0 : 0 < γ := by simp only [γ]; rw [sub_pos, div_lt_iff₀ hP0]; linarith
  have hγ1 : γ < 1 := by
    have : 1 < 2 / P := by rw [lt_div_iff₀ hP0]; linarith
    simp only [γ]
    linarith
  have hσ : 1 - γ = 2 / P - 1 := by simp only [γ]; ring
  set C₁ := ENNReal.ofReal (2 ^ γ / (1 - γ))
  set C₂ := ENNReal.ofReal ((P / 2) ^ (-γ))
  set u := distribution f
  set w := distribution h
  have hu : Measurable u := antitone_distribution.measurable
  have hw : Measurable w := antitone_distribution.measurable
  -- Hölder in the level variable
  have hH (v : ℝ → ℝ≥0∞) (hv : Measurable v) (a : ℝ) (ha : 0 < a) :
      ∫⁻ b in Ioo 0 a, v b ^ (1 - γ) ≤ C₂ * ENNReal.ofReal (a ^ (P - 1)) *
        (∫⁻ b in Ioi 0, v b * ENNReal.ofReal (b ^ (P - 1))) ^ (1 - γ) := by
    rw [hσ]
    refine (lintegral_rpow_le hv hP1 hP2 ha).trans (le_of_eq ?_)
    rw [holder_const hP0 ha]
  have hrP : Measurable fun a : ℝ => ENNReal.ofReal (a ^ (P - 1)) := by fun_prop
  have hmono : Monotone fun a => ∫⁻ b in Ioo 0 a, w b ^ (1 - γ) := fun _ _ hab =>
    lintegral_mono_set (Ioo_subset_Ioo_right hab)
  rw [lintegral_eq_pairing hf hf0 hh hh0]
  have hsplit : ∀ a ∈ Ioi (0 : ℝ), ∫⁻ b in Ioi 0, pairing γ {x | a < f x} {y | b < h y} ≤
      C₁ * u a * (∫⁻ b in Ioo 0 a, w b ^ (1 - γ)) + ∫⁻ b in Ici a, C₁ * w b * u a ^ (1 - γ) := by
    intro a ha
    rw [← Ioo_union_Ici_eq_Ioi (show (0 : ℝ) < a from ha),
      lintegral_union measurableSet_Ici (Set.disjoint_left.2 fun b (hb : b ∈ Ioo 0 a)
        (hb' : b ∈ Ici a) => (not_le.2 hb.2) hb')]
    have h1 : ∫⁻ b in Ioo 0 a, pairing γ {x | a < f x} {y | b < h y} ≤
        C₁ * u a * ∫⁻ b in Ioo 0 a, w b ^ (1 - γ) := by
      rw [← lintegral_const_mul _ (hw.pow_const _)]
      exact lintegral_mono fun b => pairing_le' hγ0 hγ1 _ _
    have h2 : ∫⁻ b in Ici a, pairing γ {x | a < f x} {y | b < h y} ≤
        ∫⁻ b in Ici a, C₁ * w b * u a ^ (1 - γ) := lintegral_mono fun b => by
      rw [pairing_comm]
      exact pairing_le' hγ0 hγ1 _ _
    exact add_le_add h1 h2
  have hT1 : ∫⁻ a in Ioi 0, C₁ * u a * ∫⁻ b in Ioo 0 a, w b ^ (1 - γ) ≤
      C₁ * C₂ * levelNorm P f * levelNorm P h ^ (1 - γ) := by
    calc ∫⁻ a in Ioi 0, C₁ * u a * ∫⁻ b in Ioo 0 a, w b ^ (1 - γ)
        ≤ ∫⁻ a in Ioi 0, (C₁ * C₂ * levelNorm P h ^ (1 - γ)) *
            (u a * ENNReal.ofReal (a ^ (P - 1))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
          refine (mul_le_mul_right (hH w hw a ha) _).trans (le_of_eq ?_)
          rw [show levelNorm P h = ∫⁻ b in Ioi 0, w b * ENNReal.ofReal (b ^ (P - 1)) from rfl]
          ring
      _ = _ := by
          have hm : Measurable fun a => u a * ENNReal.ofReal (a ^ (P - 1)) := hu.mul hrP
          rw [lintegral_const_mul _ hm,
            show levelNorm P f = ∫⁻ a in Ioi 0, u a * ENNReal.ofReal (a ^ (P - 1)) from rfl]
          ring
  have hT2 : ∫⁻ a in Ioi 0, ∫⁻ b in Ici a, C₁ * w b * u a ^ (1 - γ) ≤
      C₁ * C₂ * levelNorm P h * levelNorm P f ^ (1 - γ) := by
    rw [lintegral_triangle_swap ((measurable_const.mul (hw.comp measurable_snd)).mul
      ((hu.comp measurable_fst).pow_const _))]
    calc ∫⁻ b in Ioi 0, ∫⁻ a in Ioc 0 b, C₁ * w b * u a ^ (1 - γ)
        = ∫⁻ b in Ioi 0, C₁ * w b * ∫⁻ a in Ioo 0 b, u a ^ (1 - γ) := by
          refine lintegral_congr fun b => ?_
          rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_const_mul _ (hu.pow_const _)]
      _ ≤ ∫⁻ b in Ioi 0, (C₁ * C₂ * levelNorm P f ^ (1 - γ)) *
            (w b * ENNReal.ofReal (b ^ (P - 1))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
          refine (mul_le_mul_right (hH u hu b hb) _).trans (le_of_eq ?_)
          rw [show levelNorm P f = ∫⁻ a in Ioi 0, u a * ENNReal.ofReal (a ^ (P - 1)) from rfl]
          ring
      _ = _ := by
          have hm : Measurable fun a => w a * ENNReal.ofReal (a ^ (P - 1)) := hw.mul hrP
          rw [lintegral_const_mul _ hm,
            show levelNorm P h = ∫⁻ a in Ioi 0, w a * ENNReal.ofReal (a ^ (P - 1)) from rfl]
          ring
  calc ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, pairing γ {x | a < f x} {y | b < h y}
      ≤ ∫⁻ a in Ioi 0, (C₁ * u a * (∫⁻ b in Ioo 0 a, w b ^ (1 - γ)) +
          ∫⁻ b in Ici a, C₁ * w b * u a ^ (1 - γ)) := setLIntegral_mono' measurableSet_Ioi hsplit
    _ = (∫⁻ a in Ioi 0, C₁ * u a * ∫⁻ b in Ioo 0 a, w b ^ (1 - γ)) +
          ∫⁻ a in Ioi 0, ∫⁻ b in Ici a, C₁ * w b * u a ^ (1 - γ) :=
        lintegral_add_left (f := fun a => C₁ * u a * ∫⁻ b in Ioo 0 a, w b ^ (1 - γ))
          (by exact (measurable_const.mul hu).mul hmono.measurable) _
    _ ≤ C₁ * C₂ * levelNorm P f * levelNorm P h ^ (1 - γ) +
          C₁ * C₂ * levelNorm P h * levelNorm P f ^ (1 - γ) := add_le_add hT1 hT2
    _ = _ := by rw [hσ]; ring

end HLS
