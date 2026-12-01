/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Products of square-integrable wave functions

The function `(x,y) ↦ f x * conj (g y)` belongs to the product L² space.

## i. Overview

Fubini's theorem factors the inner product of two product kernels and gives the exact norm
of each kernel. The construction is linear in its first input and conjugate-linear in its second.

## ii. Key results

- `MeasureTheory.L2.productKernel_inner` factors the kernel inner product.
- `MeasureTheory.L2.productKernel_apply_ae` gives the pointwise formula.

## iii. Table of contents

- A. Product kernels

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open Filter Measure
open scoped InnerProductSpace ComplexConjugate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

/-! ## A. Product kernels -/

omit [SFinite μ] [SFinite ν] in
private lemma memLp_productKernel (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y => f p.1 * conj (g p.2)) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm _).2
  · simpa only [norm_mul, Complex.norm_conj, mul_pow] using
      ((Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq)
  · exact (Lp.aestronglyMeasurable f).comp_fst.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).comp_snd)

/-- The product before bundling its dependence on the two factors. -/
private def kernel (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_productKernel f g).toLp _

omit [SFinite μ] [SFinite ν] in
private lemma coe_kernel (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(kernel f g) =ᵐ[μ.prod ν] fun p => f p.1 * conj (g p.2) :=
  (memLp_productKernel f g).coeFn_toLp

private lemma inner_kernel (f u : Lp ℂ 2 μ) (g v : Lp ℂ 2 ν) :
    inner ℂ (kernel f g) (kernel u v) = inner ℂ f u * inner ℂ v g := by
  simp only [inner_def]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [coe_kernel f g, coe_kernel u v] with p h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply, map_mul, starRingEnd_self_apply]
  ring

private lemma norm_kernel (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : ‖kernel f g‖ = ‖f‖ * ‖g‖ := by
  have he := inner_kernel f f g g
  simp only [inner_self_eq_norm_sq_to_K] at he
  have hs : ‖kernel f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow]
    exact_mod_cast he
  nlinarith [norm_nonneg (kernel f g), mul_nonneg (norm_nonneg f) (norm_nonneg g)]

/-- Product kernels as a bounded sesquilinear map on two L² spaces. -/
def productKernel (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν →L⋆[ℂ] Lp ℂ 2 (μ.prod ν) := by
  let b := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (kernel (μ := μ) (ν := ν))
    (fun f u g => by
      apply Lp.ext
      filter_upwards [coe_kernel (f + u) g, coe_kernel f g, coe_kernel u g,
        (Lp.coeFn_add f u).comp_tendsto quasiMeasurePreserving_fst.tendsto_ae,
        Lp.coeFn_add (kernel f g) (kernel u g)] with p h₁ h₂ h₃ h₄ h₅
      simp only [Function.comp_apply, Pi.add_apply] at h₄ h₅
      rw [h₁, h₅, h₄, h₂, h₃, add_mul])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [coe_kernel (c • f) g, coe_kernel f g,
        (Lp.coeFn_smul c f).comp_tendsto quasiMeasurePreserving_fst.tendsto_ae,
        Lp.coeFn_smul c (kernel f g)] with p h₁ h₂ h₃ h₄
      simp only [Function.comp_apply, Pi.smul_apply] at h₃
      rw [h₁, RingHom.id_apply, h₄]
      change (c • f) p.1 * _ = c * kernel f g p
      rw [h₃]
      change c * f p.1 * _ = _
      rw [h₂, mul_assoc])
    (fun f g v => by
      apply Lp.ext
      filter_upwards [coe_kernel f (g + v), coe_kernel f g, coe_kernel f v,
        (Lp.coeFn_add g v).comp_tendsto quasiMeasurePreserving_snd.tendsto_ae,
        Lp.coeFn_add (kernel f g) (kernel f v)] with p h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₅]
      change f p.1 * conj ((g + v) p.2) = kernel f g p + kernel f v p
      simp only [Function.comp_apply, Pi.add_apply] at h₄
      rw [h₄]
      simp [h₂, h₃, mul_add])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [coe_kernel f (c • g), coe_kernel f g,
        (Lp.coeFn_smul c g).comp_tendsto quasiMeasurePreserving_snd.tendsto_ae,
        Lp.coeFn_smul (starRingEnd ℂ c) (kernel f g)] with p h₁ h₂ h₃ h₄
      simp only [Function.comp_apply, Pi.smul_apply] at h₃
      rw [h₁, h₄]
      change f p.1 * conj ((c • g) p.2) = conj c * kernel f g p
      rw [h₃]
      simp [h₂, mul_left_comm])
  exact b.mkContinuous₂ 1 (fun f g => by change ‖kernel f g‖ ≤ _; simp [norm_kernel])

lemma productKernel_apply_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(productKernel μ ν f g) =ᵐ[μ.prod ν] fun p => f p.1 * conj (g p.2) := coe_kernel f g

lemma productKernel_inner (f u : Lp ℂ 2 μ) (g v : Lp ℂ 2 ν) :
    inner ℂ (productKernel μ ν f g) (productKernel μ ν u v) = inner ℂ f u * inner ℂ v g :=
  inner_kernel f u g v

lemma norm_productKernel (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ‖productKernel μ ν f g‖ = ‖f‖ * ‖g‖ := norm_kernel f g

end MeasureTheory.L2
