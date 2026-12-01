/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Total families in product L² spaces

## i. Overview

Products of total families detect every square-integrable function on a product
measure space. Countability of the family tested on each slice gives a common
exceptional null set. No normalization or orthogonality of the families is needed.

## ii. Key results

- `IsTotal.prod` passes completeness from two factors to their product.
- `IsTotal.fin_prod` proves completeness for a finite family of coordinate measure spaces.

## iii. Table of contents

- A. Integral coefficients
- B. Totality

## iv. References

- Mathlib, `MeasureTheory.integral_prod`.
-/

@[expose] public noncomputable section

namespace L2Total

open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace Topology

variable {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-! ## A. Integral coefficients -/

/-- The raw integral coefficient agrees with the Hilbert-space inner product. -/
lemma inner_toLp {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

private lemma norm_sq {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have he : inner ℂ (hf.toLp f) (hf.toLp f) = ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using! inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [← he, inner_toLp]
  calc
    _ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    _ = _ := integral_ofReal

lemma memLp_product {f : α → ℂ} {g : β → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β => f p.1 * g p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    (hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq)

private lemma slice_memLp [SFinite μ] [SFinite ν] {f : α × β → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.norm.integrable_sq.prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

private lemma coefficient_memLp [SFinite μ] [SFinite ν] {f : α × β → ℂ} {g : β → ℂ}
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 ν) :
    MemLp (fun x => ∫ y, conj (g y) * f (x, y) ∂ν) 2 μ := by
  have hm : AEStronglyMeasurable (fun p : α × β => conj (g p.2) * f p) (μ.prod ν) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd).mul
      hf.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm.integral_prod_right').mpr
  refine (hf.norm.integrable_sq.integral_prod_left.const_mul (‖hg.toLp g‖ ^ 2)).mono' ?_ ?_
  · exact hm.integral_prod_right'.norm.pow 2
  · filter_upwards [slice_memLp hf] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← inner_toLp hg hx, ← norm_sq hx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-! ## B. Totality -/

/-- Vanishing of all coefficients of a square-integrable function implies it is zero a.e. -/
def IsTotal (μ : Measure α) (u : ι → α → ℂ) : Prop :=
  ∀ g : α → ℂ, MemLp g 2 μ → (∀ i, (∫ x, conj (u i x) * g x ∂μ) = 0) → g =ᵐ[μ] 0

/-- Products of two total L² families are total for the product measure. -/
lemma IsTotal.prod [SFinite μ] [SFinite ν] [Countable κ] {u : ι → α → ℂ} {v : κ → β → ℂ}
    (hu : IsTotal μ u) (hv : IsTotal ν v) (hU : ∀ i, MemLp (u i) 2 μ)
    (hV : ∀ j, MemLp (v j) 2 ν) :
    IsTotal (μ.prod ν) (fun (ij : ι × κ) (p : α × β) => u ij.1 p.1 * v ij.2 p.2) := by
  intro f hf hz
  have hc (j : κ) : (fun x => ∫ y, conj (v j y) * f (x, y) ∂ν) =ᵐ[μ] 0 := by
    apply hu _ (coefficient_memLp hf (hV j))
    intro i
    let t (p : α × β) := conj (u i p.1 * v j p.2) * f p
    have hUV := memLp_product (hU i) (hV j)
    have hm : MemLp (fun p : α × β => conj (u i p.1 * v j p.2)) 2 (μ.prod ν) :=
      hUV.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hUV.aestronglyMeasurable)
        (Eventually.of_forall fun p => by simp)
    have hi : Integrable t (μ.prod ν) := hm.integrable_mul hf
    have h := hz (i, j)
    change (∫ p, t p ∂μ.prod ν) = 0 at h
    rw [integral_prod _ hi] at h
    simpa only [t, map_mul, mul_assoc, integral_const_mul] using h
  have hh : ∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[ν] 0 := by
    filter_upwards [ae_all_iff.mpr hc, slice_memLp hf] with x hx hfx
    exact hv _ hfx hx
  have hi := hf.norm.integrable_sq
  have hz' : (∫ p, ‖f p‖ ^ 2 ∂μ.prod ν) = 0 := by
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hh] with x hx
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    simp [hy]
  have hh' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) hi).mp hz'
  filter_upwards [hh'] with p hp
  simpa using hp

lemma IsTotal.comp {v : ι → β → ℂ} (hv : IsTotal ν v) (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) : IsTotal μ (fun i x => v i (e x)) := by
  intro g hg hz
  have hh := hv (g ∘ e.symm) (hg.comp_measurePreserving he.symm) (fun i => by
    rw [← he.integral_comp']
    simpa using hz i)
  have ha := he.quasiMeasurePreserving.ae hh
  filter_upwards [ha] with x hx
  simpa using hx

private lemma memLp_pi {d : ℕ} {X : Fin d → Type*} [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)] {f : ∀ i, X i → ℂ}
    (h : ∀ i, MemLp (f i) 2 (m i)) :
    MemLp (fun x : ∀ i, X i => ∏ i, f i (x i)) 2 (Measure.pi m) := by
  have hm : AEStronglyMeasurable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi m) := by
    apply Finset.aestronglyMeasurable_fun_prod
    intro i _
    exact (h i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval m i)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_prod, Finset.prod_pow] using
    Integrable.fintype_prod_dep (fun i => (h i).norm.integrable_sq)

/-- Finite tensor products of countably indexed total families are total. The individual
domains and measures may vary between the coordinates. -/
lemma IsTotal.fin_prod {d : ℕ} {X : Fin d → Type*} [∀ i, MeasurableSpace (X i)]
    (m : ∀ i, Measure (X i)) [∀ i, SigmaFinite (m i)] [Countable ι]
    (f : ∀ i, ι → X i → ℂ) (hf : ∀ i, IsTotal (m i) (f i))
    (h₂ : ∀ i j, MemLp (f i j) 2 (m i)) :
    IsTotal (Measure.pi m) (fun (j : Fin d → ι) x => ∏ i, f i (j i) (x i)) := by
  induction d with
  | zero =>
    intro g hg hz
    have h := hz (fun i => Fin.elim0 i)
    let x₀ : ∀ i, X i := fun i => Fin.elim0 i
    have hc : g = fun _ => g x₀ := funext fun x => congrArg g (Subsingleton.elim x x₀)
    rw [hc, Measure.pi_of_empty m x₀] at h
    have hz₀ : g x₀ = 0 := by simpa using h
    rw [hc, hz₀]
    rfl
  | succ n ih =>
    have h := (hf 0).prod (ih (fun i => m i.succ) (fun i => f i.succ)
      (fun i => hf i.succ) (fun i => h₂ i.succ)) (h₂ 0) (fun j => memLp_pi
        (fun i => h₂ i.succ (j i)))
    have hh := h.comp _ (measurePreserving_piFinSuccAbove m 0)
    intro g hg hz
    apply hh g hg
    rintro ⟨i, j⟩
    change (∫ x, conj (f 0 i (x 0) * ∏ k, f k.succ (j k) (x k.succ)) * g x ∂_) = 0
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hz (Fin.cons i j)

/-- Integral totality is equivalent to density of the algebraic span in the Hilbert space. -/
lemma total_iff_span {u : ι → α → ℂ} (h : ∀ i, MemLp (u i) 2 μ) :
    IsTotal μ u ↔ (Submodule.span ℂ (range fun i => (h i).toLp (u i))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  constructor
  · intro ht g hg
    apply Lp.ext
    apply (ht _ (Lp.memLp g) ?_).trans
    · exact (Lp.coeFn_zero ..).symm
    intro i
    have hi := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (s := range fun j => (h j).toLp (u j)) (mem_range_self i)) hg
    simpa [← inner_toLp (h i) (Lp.memLp g)] using hi
  · intro ht g hg hz
    have hm : hg.toLp g ∈ (Submodule.span ℂ (range fun i => (h i).toLp (u i)))ᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx
        simpa [inner_toLp] using hz i
      | zero => simp
      | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
      | smul c _ _ hx => simp [inner_smul_left, hx]
    have hzero := ht _ hm
    exact hg.coeFn_toLp.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ..)

end L2Total
