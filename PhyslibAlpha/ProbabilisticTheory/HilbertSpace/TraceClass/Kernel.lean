/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.MeasureTheory.ProductKernel
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Sesquilinear
public import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution

/-!
# Square-integrable kernels of trace-class operators

Trace-class operators give square-integrable kernels through any two bounded observation maps.

## i. Overview

The rank-one formula extends in trace norm to all inputs. Testing against product kernels
recovers matrix elements of the observed operator. In particular, the scalar L² kernel
representation is injective.

## ii. Key results

- `inner_kernelEntry` computes the matrix elements of an arbitrary trace-class input.
- `toKernel_injective` gives faithfulness of the scalar kernel representation.

## iii. Table of contents

- A. Kernel entries and matrix elements
- B. Free propagation

## iv. References

None.
-/

public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-! ## A. Kernel entries and matrix elements -/

/-- The product-measure kernel seen by observations `L` on the left and `R` on the right. -/
def kernelEntry (L : H →L[ℂ] Lp ℂ 2 μ) (R : H →L[ℂ] Lp ℂ 2 ν) :
    TraceClass H →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  liftSesquilinear ((L2.productKernel μ ν).bilinearComp L R)

lemma kernelEntry_rankOne (L : H →L[ℂ] Lp ℂ 2 μ) (R : H →L[ℂ] Lp ℂ 2 ν) (x y : H) :
    kernelEntry L R (rankOneTraceClass x y) = L2.productKernel μ ν (L x) (R y) := by
  rw [kernelEntry, liftSesquilinear_rankOne, bilinearComp_apply]

/-- If two wave operators mix bounded observations by scalar coefficients, their two-sided
action on any trace-class input mixes the product kernels by the conjugate coefficients on
the right. The observation spaces, index sets and operators on either side are independent. -/
lemma kernelEntry_sandwich_sum {I J : Type*} [Fintype I] [Fintype J]
    (L : H →L[ℂ] Lp ℂ 2 μ) (R : H →L[ℂ] Lp ℂ 2 ν)
    (F : I → H →L[ℂ] Lp ℂ 2 μ) (G : J → H →L[ℂ] Lp ℂ 2 ν)
    (A D : H →L[ℂ] H) (s : I → ℂ) (t : J → ℂ)
    (hL : ∀ x, L (A x) = ∑ i, s i • F i x) (hR : ∀ y, R (D y) = ∑ j, t j • G j y)
    (T : TraceClass H) :
    kernelEntry L R (sandwich A (star D) T) =
      ∑ i, ∑ j, (s i * conj (t j)) • kernelEntry (F i) (G j) T := by
  have he : kernelEntry L R ∘L sandwich A (star D) =
      ∑ i, ∑ j, (s i * conj (t j)) • kernelEntry (F i) (G j) := by
    apply ext_rankOne
    intro x y
    simp only [comp_apply, sandwich_rankOne, kernelEntry_rankOne, hL, hR, map_sum,
      map_smul, sum_apply, smul_apply, map_smulₛₗ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simpa only [comp_apply, sum_apply, smul_apply] using DFunLike.congr_fun he T

/-- Testing the observed kernel recovers the matrix element of `L T R†` for every input. -/
lemma inner_kernelEntry (L : H →L[ℂ] Lp ℂ 2 μ) (R : H →L[ℂ] Lp ℂ 2 ν)
    (T : TraceClass H) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⟪L2.productKernel μ ν f g, kernelEntry L R T⟫_ℂ = ⟪f, L (T.1 (R.adjoint g))⟫_ℂ := by
  let A := innerSL ℂ (L2.productKernel μ ν f g) ∘L kernelEntry L R
  let D := innerSL ℂ f ∘L L ∘L ContinuousLinearMap.apply ℂ H (R.adjoint g) ∘L operatorMap
  have he : A = D := by
    apply ext_rankOne
    intro x y
    simp only [A, D, comp_apply, operatorMap_apply, apply_apply]
    change ⟪_, kernelEntry L R (rankOneTraceClass x y)⟫_ℂ =
      ⟪f, L ((rankOneTraceClass x y).1 (R.adjoint g))⟫_ℂ
    rw [kernelEntry_rankOne, L2.productKernel_inner]
    change _ = ⟪f, L ((inner ℂ y (R.adjoint g)) • x)⟫_ℂ
    rw [map_smul, inner_smul_right, R.adjoint_inner_right, mul_comm]
  simpa only [A, D, comp_apply, operatorMap_apply, apply_apply, innerSL_apply_apply] using
    DFunLike.congr_fun he T

/-- A trace-class operator on scalar L² as an L² function of two variables. -/
def toKernel (μ : Measure X) [SFinite μ] :
    TraceClass (Lp ℂ 2 μ) →L[ℂ] Lp ℂ 2 (μ.prod μ) :=
  kernelEntry (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)

lemma toKernel_injective : Function.Injective (toKernel μ) := by
  intro T S he
  apply Subtype.ext
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  have ht := inner_kernelEntry (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) T y x
  have hs := inner_kernelEntry (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) S y x
  simpa [toKernel, ContinuousLinearMap.adjoint_id] using
    ht.symm.trans ((congrArg (inner ℂ (L2.productKernel μ μ y x)) he).trans hs)

/-- Two separating families of scalar observations determine every trace-class input
through the corresponding array of product kernels. -/
lemma kernelEntry_family_injective {I J : Type*}
    (L : I → H →L[ℂ] Lp ℂ 2 μ) (R : J → H →L[ℂ] Lp ℂ 2 ν)
    (hL : Function.Injective (fun x i => L i x)) (hR : Function.Injective (fun x j => R j x)) :
    Function.Injective (fun (T : TraceClass H) i j => kernelEntry (L i) (R j) T) := by
  intro T S h
  have hr (j : J) (g : Lp ℂ 2 ν) : T.1 ((R j).adjoint g) = S.1 ((R j).adjoint g) := by
    apply hL
    funext i
    apply ext_inner_left ℂ
    intro f
    rw [← inner_kernelEntry, ← inner_kernelEntry]
    exact congrArg (inner ℂ (L2.productKernel μ ν f g)) (congrFun (congrFun h i) j)
  have hs (y : H) : T.1.adjoint y = S.1.adjoint y := by
    apply hR
    funext j
    apply ext_inner_right ℂ
    intro g
    rw [← (R j).adjoint_inner_right, ← (R j).adjoint_inner_right, T.1.adjoint_inner_left,
      S.1.adjoint_inner_left, hr]
  apply Subtype.ext
  simpa only [adjoint_adjoint] using congrArg (fun A : H →L[ℂ] H => A.adjoint)
    (ContinuousLinearMap.ext hs)

/-! ## B. Free propagation -/

/-- Free phase evolution of the two wave arguments multiplies the kernel by the phase for
their difference in energy. The two observations may act on different measure spaces. -/
lemma productKernel_phaseMul {ω : X → ℝ} {η : Y → ℝ} (hω : Measurable ω) (hη : Measurable η)
    (t : ℝ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    L2.productKernel μ ν (L2.phaseMul μ hω t f) (L2.phaseMul ν hη t g) =
      L2.phaseMul (μ.prod ν) ((hω.comp measurable_fst).sub (hη.comp measurable_snd)) t
        (L2.productKernel μ ν f g) := by
  apply Lp.ext
  filter_upwards [L2.productKernel_apply_ae (L2.phaseMul μ hω t f) (L2.phaseMul ν hη t g),
    (L2.phaseMul_apply_ae hω t f).comp_tendsto Measure.quasiMeasurePreserving_fst.tendsto_ae,
    (L2.phaseMul_apply_ae hη t g).comp_tendsto Measure.quasiMeasurePreserving_snd.tendsto_ae,
    L2.phaseMul_apply_ae ((hω.comp measurable_fst).sub (hη.comp measurable_snd)) t
      (L2.productKernel μ ν f g), L2.productKernel_apply_ae f g] with p hp hf hg hd hk
  simp only [Function.comp_apply, smul_eq_mul] at hf hg hd
  rw [hp, hd, hf, hg, hk]
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) by intros; ring,
    ← Complex.exp_add]
  congr 2
  simp only [Pi.sub_apply, Function.comp_apply]
  push_cast
  ring

/-- Observations intertwining a wave operator with phase multiplication transport its
conjugation action to the energy-difference phase on kernels. -/
lemma kernelEntry_kraus_phaseMul (L : H →L[ℂ] Lp ℂ 2 μ) (R : H →L[ℂ] Lp ℂ 2 ν)
    {ω : X → ℝ} {η : Y → ℝ} (hω : Measurable ω) (hη : Measurable η) (t : ℝ)
    (A : H →L[ℂ] H) (hl : ∀ x, L (A x) = L2.phaseMul μ hω t (L x))
    (hr : ∀ y, R (A y) = L2.phaseMul ν hη t (R y)) (T : TraceClass H) :
    kernelEntry L R (kraus A T) =
      L2.phaseMul (μ.prod ν) ((hω.comp measurable_fst).sub (hη.comp measurable_snd)) t
        (kernelEntry L R T) := by
  let D := L2.phaseMul (μ.prod ν) ((hω.comp measurable_fst).sub (hη.comp measurable_snd)) t
    (E := ℂ)
  have he : kernelEntry L R ∘L kraus A = D ∘L kernelEntry L R := by
    apply ext_rankOne
    intro x y
    simpa only [comp_apply, kraus_rankOne, kernelEntry_rankOne, hl, hr] using
      productKernel_phaseMul hω hη t (L x) (R y)
  exact DFunLike.congr_fun he T

/-- The energy-difference multiplier intertwines the exact free conjugation on trace class
with the product-measure kernel representation. -/
lemma toKernel_kraus_phaseMul {ω : X → ℝ} (hω : Measurable ω) (t : ℝ) (T : TraceClass (Lp ℂ 2 μ)) :
    toKernel μ (kraus (L2.phaseMul μ hω t) T) =
      L2.phaseMul (μ.prod μ) ((hω.comp measurable_fst).sub (hω.comp measurable_snd)) t
        (toKernel μ T) := by
  exact kernelEntry_kraus_phaseMul (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    hω hω t _ (fun _ => rfl) (fun _ => rfl) T

end PhyslibAlpha.ProbabilisticTheory.TraceClass
