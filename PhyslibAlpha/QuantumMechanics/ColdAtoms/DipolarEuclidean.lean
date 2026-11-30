/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Convolution
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpinor
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Euclidean dipolar spinor dynamics in the Fourier Wiener space

The three-dimensional Fourier equation has a local flow for integrable spin amplitudes.

## i. Overview

The wave vector ranges over all of Euclidean three-space with Lebesgue measure.
Each spin component is an equivalence class in Fourier-side `L¹`. The contact and
dipolar terms are actual Lebesgue convolutions. In the interaction picture,
the free propagator is multiplication by a unit-modulus quadratic phase.
The spin-density tensor uses the spin-one matrices of `DipolarSpinor`. The overall
Fourier normalization is absorbed into the coupling constants, and `κ` sets the
free dispersion. This is a mild-solution result for the momentum-space formulation
with the physical dipolar symbol. It does not require taking a large-box limit.

## ii. Key results

- `norm_convolution_le` is Young's (L^1) estimate.
- `exists_spinOne_solution` gives a Duhamel solution of the full-space spin-one equation,
  unique among continuous mild solutions on their common time interval.
- `exists_spinOne_flow` gives local Lipschitz dependence on the starting spinor.
- `exists_mildSolutions_tendstoUniformlyOn` gives stability under bounded symbol approximations.
- `exists_spinOne_cutoffSolutions` removes a high-momentum cutoff from the dipolar term.
- `exists_spinOne_spatial_cutoff_limit` gives uniform convergence after Fourier reconstruction.

## iii. Table of contents

- A. Fourier convolution and multiplication
- B. The free propagator
- C. Multicomponent contact and dipolar interactions
- D. The spin-one Fourier symbol
- E. Local well-posedness
- F. Convergence of regularized evolutions

## iv. References

- R. Carles, P. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*, Lemma 2.3 for the Fourier symbol. https://arxiv.org/abs/0805.0716
- M. O. Borgh, J. Lovegrove and J. Ruostekoski, *Internal structure and stability of vortices
  in a dipolar spinor Bose–Einstein condensate*, Eqs. (8)–(11), Appendix A.
  https://eprints.soton.ac.uk/407674/1/dipolar_structure_pra_final.pdf
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarEuclidean

open MeasureTheory ContinuousLinearMap Filter Set Metric
open scoped ENNReal NNReal Convolution ComplexConjugate Topology

/-! ## A. Fourier convolution and multiplication -/

/-- Continuous wave vectors in three dimensions. -/
abbrev Wave := EuclideanSpace ℝ (Fin 3)

/-- Fourier amplitudes of one spin component. -/
abbrev Amplitude := Wave →₁[(volume : Measure Wave)] ℂ

/-- Complex multiplication as a continuous bilinear map. -/
abbrev bilinear := ContinuousLinearMap.mul ℂ ℂ

/-- The measurable representative of a Fourier amplitude is integrable. -/
lemma integrableAmplitude (a : Amplitude) : Integrable (a : Wave → ℂ) :=
  memLp_one_iff_integrable.mp (Lp.memLp a)

private lemma norm_sub_rep (a b : Amplitude) :
    ‖a - b‖ = ∫ k, ‖a k - b k‖ := by
  simpa [dist_eq_norm] using L1.dist_eq_integral_dist a b

/-- The Fourier convolution, packaged as a Lebesgue `L¹` amplitude. -/
def convolve (a b : Amplitude) : Amplitude :=
  ((integrableAmplitude a).integrable_convolution bilinear (integrableAmplitude b)).toL1
    ((a : Wave → ℂ) ⋆[bilinear] (b : Wave → ℂ))

private lemma coe_convolve (a b : Amplitude) :
    ⇑(convolve a b) =ᵐ[volume] ((a : Wave → ℂ) ⋆[bilinear] (b : Wave → ℂ)) :=
  Integrable.coeFn_toL1 _

/-- Young's inequality for two integrable Fourier amplitudes. -/
lemma norm_convolution_le (a b : Amplitude) : ‖convolve a b‖ ≤ ‖a‖ * ‖b‖ := by
  let μ : Measure Wave := volume
  let f := fun p : Wave × Wave => a p.2 * b (p.1 - p.2)
  have hf : Integrable f (μ.prod μ) := (integrableAmplitude a).convolution_integrand bilinear
    (integrableAmplitude b)
  have hi := hf.norm.integral_prod_left
  have hc : (fun k => ‖convolve a b k‖) =ᵐ[volume]
      fun k => ‖((a : Wave → ℂ) ⋆[bilinear] (b : Wave → ℂ)) k‖ :=
    (coe_convolve a b).fun_comp norm
  rw [L1.norm_eq_integral_norm, integral_congr_ae hc]
  calc
    _ ≤ ∫ k, ∫ q, ‖a q * b (k - q)‖ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
      exact ae_of_all _ fun k => norm_integral_le_integral_norm (fun q => f (k, q))
    _ = ∫ q, ∫ k, ‖a q * b (k - q)‖ := integral_integral_swap hf.norm
    _ = _ := by
      simp_rw [norm_mul, integral_const_mul, L1.norm_eq_integral_norm]
      have h (q : Wave) : ∫ k : Wave, ‖b (k - q)‖ = ∫ k : Wave, ‖b k‖ := by
        simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun k => ‖b k‖) (-q)
      simp_rw [h, integral_mul_const]

private lemma convolve_add_left (a b c : Amplitude) :
    convolve (a + b) c = convolve a c + convolve b c := by
  apply Lp.ext
  refine (coe_convolve (a + b) c).trans ?_
  rw [convolution_congr bilinear (Lp.coeFn_add a b) (EventuallyEq.rfl)]
  have ha := ((integrableAmplitude a).convolution_integrand bilinear
    (integrableAmplitude c)).prod_right_ae
  have hb := ((integrableAmplitude b).convolution_integrand bilinear
    (integrableAmplitude c)).prod_right_ae
  filter_upwards [ha, hb, coe_convolve a c, coe_convolve b c,
    Lp.coeFn_add (convolve a c) (convolve b c)] with k h₁ h₂ e₁ e₂ e
  refine Eq.trans ?_ (e.trans (congrArg₂ (· + ·) e₁ e₂)).symm
  exact ConvolutionExistsAt.add_distrib h₁ h₂

private lemma convolve_add_right (a b c : Amplitude) :
    convolve a (b + c) = convolve a b + convolve a c := by
  apply Lp.ext
  refine (coe_convolve a (b + c)).trans ?_
  rw [convolution_congr bilinear (EventuallyEq.rfl) (Lp.coeFn_add b c)]
  have hb := ((integrableAmplitude a).convolution_integrand bilinear
    (integrableAmplitude b)).prod_right_ae
  have hc := ((integrableAmplitude a).convolution_integrand bilinear
    (integrableAmplitude c)).prod_right_ae
  filter_upwards [hb, hc, coe_convolve a b, coe_convolve a c,
    Lp.coeFn_add (convolve a b) (convolve a c)] with k h₁ h₂ e₁ e₂ e
  refine Eq.trans ?_ (e.trans (congrArg₂ (· + ·) e₁ e₂)).symm
  exact ConvolutionExistsAt.distrib_add h₁ h₂

private lemma convolve_sub_left (a b c : Amplitude) :
    convolve (a - b) c = convolve a c - convolve b c := by
  exact eq_sub_iff_add_eq.mpr (by rw [← convolve_add_left, sub_add_cancel])

lemma convolve_sub_right (a b c : Amplitude) :
    convolve a (b - c) = convolve a b - convolve a c := by
  exact eq_sub_iff_add_eq.mpr (by rw [← convolve_add_right, sub_add_cancel])

/-- A bounded measurable multiplier on Fourier amplitudes. -/
structure Symbol where
  /-- Pointwise symbol. -/
  toFun : Wave → ℂ
  /-- Measurability in the wave vector. -/
  measurable : Measurable toFun
  /-- A nonnegative bound for the modulus. -/
  bound : ℝ≥0
  /-- The bound holds at every wave vector. -/
  norm_le : ∀ k, ‖toFun k‖ ≤ bound

/-- Applying a bounded multiplier preserves integrability. -/
lemma integrable_mulSymbol (m : Symbol) (a : Amplitude) :
    Integrable (fun k => m.toFun k * a k) := by
  refine ((integrableAmplitude a).norm.const_mul (m.bound : ℝ)).mono'
    (m.measurable.aestronglyMeasurable.mul (integrableAmplitude a).aestronglyMeasurable) ?_
  exact ae_of_all _ fun k => by rw [norm_mul]; gcongr; exact m.norm_le k

/-- Apply a multiplier pointwise in momentum space. -/
def mulSymbol (m : Symbol) (a : Amplitude) : Amplitude :=
  (integrable_mulSymbol m a).toL1 (fun k => m.toFun k * a k)

lemma coe_mulSymbol (m : Symbol) (a : Amplitude) :
    ⇑(mulSymbol m a) =ᵐ[volume] fun k => m.toFun k * a k := Integrable.coeFn_toL1 _

lemma norm_mulSymbol_le (m : Symbol) (a : Amplitude) :
    ‖mulSymbol m a‖ ≤ (m.bound : ℝ) * ‖a‖ := by
  rw [mulSymbol, L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
  exact integral_mono (integrable_mulSymbol m a).norm
    ((integrableAmplitude a).norm.const_mul _) (fun k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (m.norm_le k) (norm_nonneg _))

lemma mulSymbol_sub (m : Symbol) (a b : Amplitude) :
    mulSymbol m (a - b) = mulSymbol m a - mulSymbol m b := by
  apply Lp.ext
  filter_upwards [coe_mulSymbol m (a - b), coe_mulSymbol m a, coe_mulSymbol m b,
    Lp.coeFn_sub a b, Lp.coeFn_sub (mulSymbol m a) (mulSymbol m b)] with k h₁ h₂ h₃ h₄ h₅
  exact (h₁.trans ((congrArg (m.toFun k * ·) h₄).trans (mul_sub _ _ _))).trans
    (h₅.trans (congrArg₂ (· - ·) h₂ h₃)).symm

lemma mulSymbol_add (m : Symbol) (a b : Amplitude) :
    mulSymbol m (a + b) = mulSymbol m a + mulSymbol m b := by
  apply Lp.ext
  filter_upwards [coe_mulSymbol m (a + b), coe_mulSymbol m a, coe_mulSymbol m b,
    Lp.coeFn_add a b, Lp.coeFn_add (mulSymbol m a) (mulSymbol m b)] with k h₁ h₂ h₃ h₄ h₅
  exact (h₁.trans ((congrArg (m.toFun k * ·) h₄).trans (mul_add _ _ _))).trans
    (h₅.trans (congrArg₂ (· + ·) h₂ h₃)).symm

lemma mulSymbol_smul (m : Symbol) (c : ℝ) (a : Amplitude) :
    mulSymbol m (c • a) = c • mulSymbol m a := by
  apply Lp.ext
  filter_upwards [coe_mulSymbol m (c • a), coe_mulSymbol m a, Lp.coeFn_smul c a,
    Lp.coeFn_smul c (mulSymbol m a)] with k h₁ h₂ h₃ h₄
  calc
    _ = m.toFun k * (c • a k) := h₁.trans (congrArg (m.toFun k * ·) h₃)
    _ = c • (m.toFun k * a k) := by simp [Complex.real_smul, mul_left_comm]
    _ = _ := (h₄.trans (congrArg (c • ·) h₂)).symm

/-- Momentum reflection followed by complex conjugation preserves integrability. -/
lemma integrable_reflection (a : Amplitude) :
    Integrable (fun k : Wave => conj (a (-k))) := by
  have h := (Measure.measurePreserving_neg (volume : Measure Wave)).integrable_comp_of_integrable
    (integrableAmplitude a)
  apply h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
  exact ae_of_all _ fun k => by simp

/-- The Fourier amplitude of the complex conjugate of a spatial field. -/
def reflect (a : Amplitude) : Amplitude :=
  (integrable_reflection a).toL1 (fun k => conj (a (-k)))

private lemma coe_reflect (a : Amplitude) : ⇑(reflect a) =ᵐ[volume] fun k => conj (a (-k)) :=
  Integrable.coeFn_toL1 _

private lemma norm_reflect (a : Amplitude) : ‖reflect a‖ = ‖a‖ := by
  rw [reflect, L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm]
  simp only [Complex.norm_conj]
  exact integral_neg_eq_self (fun k : Wave => ‖a k‖) (volume : Measure Wave)

private lemma reflect_sub (a b : Amplitude) : reflect (a - b) = reflect a - reflect b := by
  apply Lp.ext
  have h := (Lp.coeFn_sub a b).comp_tendsto
    (Measure.measurePreserving_neg (volume : Measure Wave)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [coe_reflect (a - b), coe_reflect a, coe_reflect b,
    Lp.coeFn_sub (reflect a) (reflect b), h] with k h₁ h₂ h₃ h₄ h₅
  exact (h₁.trans ((congrArg conj h₅).trans (map_sub conj _ _))).trans
    (h₄.trans (congrArg₂ (· - ·) h₂ h₃)).symm

/-! ## B. The free propagator -/

/-- The free Schrödinger multiplier for the dispersion `κ |k|²`. -/
def freeSymbol (κ t : ℝ) : Symbol where
  toFun k := Complex.exp ((↑(-t * κ * ‖k‖ ^ 2) : ℂ) * Complex.I)
  measurable := by fun_prop
  bound := 1
  norm_le k := le_of_eq (Complex.norm_exp_ofReal_mul_I _)

/-- Apply the free Schrödinger evolution to a Fourier amplitude. -/
def free (κ t : ℝ) (a : Amplitude) : Amplitude := mulSymbol (freeSymbol κ t) a

private lemma norm_freeSymbol (κ t : ℝ) (k : Wave) : ‖(freeSymbol κ t).toFun k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma norm_free (κ t : ℝ) (a : Amplitude) : ‖free κ t a‖ = ‖a‖ := by
  unfold free mulSymbol
  rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm]
  simp only [norm_mul, norm_freeSymbol, one_mul]

@[simp] lemma free_zero (κ t : ℝ) : free κ t 0 = 0 := by
  apply norm_eq_zero.mp
  simp [norm_free]

private lemma free_sub (κ t : ℝ) (a b : Amplitude) :
    free κ t (a - b) = free κ t a - free κ t b := mulSymbol_sub _ _ _

lemma tendsto_mulSymbol {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Symbol} {m₀ : Symbol} {C : ℝ≥0}
    (hC : ∀ n, (m n).bound ≤ C)
    (h : ∀ k, Tendsto (fun n => (m n).toFun k) l (𝓝 (m₀.toFun k)))
    (a : Amplitude) :
    Tendsto (fun n => mulSymbol (m n) a) l (𝓝 (mulSymbol m₀ a)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have heq (n : ι) : dist (mulSymbol (m n) a) (mulSymbol m₀ a) =
      ∫ k, ‖(m n).toFun k * a k - m₀.toFun k * a k‖ := by
    rw [dist_eq_norm, norm_sub_rep]
    apply integral_congr_ae
    filter_upwards [coe_mulSymbol (m n) a, coe_mulSymbol m₀ a] with k hn h₀
    rw [hn, h₀]
  simp_rw [heq]
  rw [show (0 : ℝ) = ∫ _ : Wave, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Wave))
    (F := fun n k => ‖(m n).toFun k * a k - m₀.toFun k * a k‖)
    (f := fun _ => (0 : ℝ)) (fun k => ((C : ℝ) + m₀.bound) * ‖a k‖) ?_ ?_
    ((integrableAmplitude a).norm.const_mul _) ?_
  · exact Eventually.of_forall fun n =>
      ((integrable_mulSymbol (m n) a).sub (integrable_mulSymbol m₀ a)).norm.aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← sub_mul, norm_mul]
      gcongr
      have hb : ((m n).bound : ℝ) ≤ C := by exact_mod_cast hC n
      exact (norm_sub_le _ _).trans (add_le_add (((m n).norm_le k).trans hb) (m₀.norm_le k))
  · apply ae_of_all
    intro k
    have ha : Tendsto (fun _ : ι => a k) l (𝓝 (a k)) := tendsto_const_nhds
    have h₀ : Tendsto (fun _ : ι => m₀.toFun k * a k) l
        (𝓝 (m₀.toFun k * a k)) := tendsto_const_nhds
    simpa using (((h k).mul ha).sub h₀).norm

private lemma free_time_continuous (κ : ℝ) (a : Amplitude) : Continuous (fun t => free κ t a) := by
  apply continuous_iff_continuousAt.2
  intro t
  exact tendsto_mulSymbol (C := 1) (fun _ => le_rfl) (fun k => by
    have h : Continuous (fun s => (freeSymbol κ s).toFun k) := by
      unfold freeSymbol
      fun_prop
    exact h.tendsto t) a

private lemma free_continuous (κ : ℝ) : Continuous (fun p : ℝ × Amplitude => free κ p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨t, a⟩
  apply tendsto_iff_dist_tendsto_zero.2
  have h₁ : Tendsto (fun p : ℝ × Amplitude => dist p.2 a) (𝓝 (t, a)) (𝓝 0) := by
    have h : Continuous (fun p : ℝ × Amplitude => dist p.2 a) :=
      continuous_snd.dist continuous_const
    simpa using (h.tendsto (t, a))
  have h₂ : Tendsto (fun p : ℝ × Amplitude => dist (free κ p.1 a) (free κ t a))
      (𝓝 (t, a)) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 (free_time_continuous κ a).continuousAt).comp
      continuous_fst.continuousAt
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using h₁.add h₂)
  intro p
  have he : dist (free κ p.1 p.2) (free κ p.1 a) = dist p.2 a := by
    rw [dist_eq_norm, dist_eq_norm, ← free_sub, norm_free]
  exact (dist_triangle _ (free κ p.1 a) _).trans_eq (by rw [he])

/-! ## C. Multicomponent contact and dipolar interactions -/

/-- Three spin components in the Cartesian basis of `DipolarSpinor.spinOne`. -/
abbrev Spin := Fin 3

/-- Spin-one spinor amplitudes in the Fourier Wiener space. -/
abbrev State := Spin → Amplitude

/-- Interaction indices for the conjugated component and the two ordinary components. -/
abbrev Inputs := Spin × Spin × Spin

/-- Each vertex maps three input components to one output via a momentum-transfer multiplier. -/
abbrev Coupling := Spin → Inputs → Symbol

/-- Convolution of one spin-density term with the remaining spin component. -/
def vertex (m : Symbol) (a b d : Amplitude) : Amplitude :=
  convolve (mulSymbol m (convolve (reflect a) b)) d

private lemma norm_vertex (m : Symbol) (a b d : Amplitude) :
    ‖vertex m a b d‖ ≤ (m.bound : ℝ) * ‖a‖ * ‖b‖ * ‖d‖ := by
  unfold vertex
  grw [norm_convolution_le, norm_mulSymbol_le, norm_convolution_le, norm_reflect]
  ring_nf
  rfl

/-- A cubic vertex vanishes if any of its three input amplitudes vanishes. -/
lemma vertex_eq_zero_of_input (m : Symbol) {a b d : Amplitude} (h : a = 0 ∨ b = 0 ∨ d = 0) :
    vertex m a b d = 0 := by
  apply norm_le_zero_iff.mp
  exact (norm_vertex ..).trans (by rcases h with h | h | h <;> simp [h])

/-- The vertex depends only on the multiplier, independently of the chosen bound. -/
lemma vertex_congr_symbol {m n : Symbol} (h : ∀ k, m.toFun k = n.toFun k) (a b d : Amplitude) :
    vertex m a b d = vertex n a b d := by
  unfold vertex
  congr 1
  apply Lp.ext
  filter_upwards [coe_mulSymbol m _, coe_mulSymbol n _] with k hm hn
  rw [hm, hn, h]

/-- A pointwise zero multiplier makes the whole cubic vertex vanish. -/
lemma vertex_eq_zero_of_symbol {m : Symbol} (h : ∀ k, m.toFun k = 0) (a b d : Amplitude) :
    vertex m a b d = 0 := by
  have hm (v : Amplitude) : mulSymbol m v = 0 := by
    apply Lp.ext
    filter_upwards [coe_mulSymbol m v] with k hk
    simp [hk, h]
  unfold vertex
  rw [hm]
  exact norm_le_zero_iff.mp ((norm_convolution_le _ _).trans (by simp))

private lemma vertex_sub₁ (m : Symbol) (a a' b d : Amplitude) :
    vertex m (a - a') b d = vertex m a b d - vertex m a' b d := by
  simp only [vertex, reflect_sub, convolve_sub_left, mulSymbol_sub]

private lemma vertex_sub₂ (m : Symbol) (a b b' d : Amplitude) :
    vertex m a (b - b') d = vertex m a b d - vertex m a b' d := by
  simp only [vertex, convolve_sub_right, convolve_sub_left, mulSymbol_sub]

private lemma vertex_sub₃ (m : Symbol) (a b d d' : Amplitude) :
    vertex m a b (d - d') = vertex m a b d - vertex m a b d' :=
  convolve_sub_right _ _ _

/-- Momentum-space spinor cubic term, including the Schrödinger factor `-i`. -/
def interaction (m : Coupling) (a b d : State) : State :=
  fun i => (-Complex.I) • ∑ q : Inputs, vertex (m i q) (a q.1) (b q.2.1) (d q.2.2)

/-- Sum of all component symbol bounds in a cubic spinor interaction. -/
def bound (m : Coupling) : ℝ≥0 := ∑ i, ∑ q, (m i q).bound

lemma symbol_bound_le (m : Coupling) (i : Spin) (q : Inputs) :
    (m i q).bound ≤ bound m := by
  unfold bound
  exact (Finset.single_le_sum (f := fun q => (m i q).bound)
    (fun _ _ => zero_le) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun i => ∑ q, (m i q).bound)
        (fun _ _ => zero_le) (Finset.mem_univ i))

lemma norm_interaction (m : Coupling) (a b d : State) :
    ‖interaction m a b d‖ ≤ (bound m : ℝ) * ‖a‖ * ‖b‖ * ‖d‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [interaction, norm_smul, norm_neg, Complex.norm_I, one_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q : Inputs, (m i q).bound * ‖a‖ * ‖b‖ * ‖d‖ := by
      apply Finset.sum_le_sum
      intro q _
      apply (norm_vertex _ _ _ _).trans
      gcongr <;> apply norm_le_pi_norm
    _ = (∑ q : Inputs, (m i q).bound : ℝ) * ‖a‖ * ‖b‖ * ‖d‖ := by
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      gcongr
      exact_mod_cast Finset.single_le_sum (f := fun j => ∑ q, (m j q).bound)
        (fun _ _ => zero_le) (Finset.mem_univ i)

private lemma interaction_sub (m : Coupling) (a b : State) :
    interaction m a a a - interaction m b b b =
      interaction m (a - b) a a + interaction m b (a - b) a + interaction m b b (a - b) := by
  funext i
  simp only [interaction, Pi.sub_apply, Pi.add_apply, vertex_sub₁, vertex_sub₂, vertex_sub₃,
    Finset.sum_sub_distrib, smul_sub]
  abel

lemma interaction_lipschitz (m : Coupling) (M : ℝ≥0) :
    LipschitzOnWith (3 * bound m * M ^ 2)
      (fun a => interaction m a a a) (closedBall (0 : State) M) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [dist_eq_norm, dist_eq_norm, interaction_sub]
  have ha' := mem_closedBall_zero_iff.mp ha
  have hb' := mem_closedBall_zero_iff.mp hb
  change _ ≤ 3 * (bound m : ℝ) * (M : ℝ) ^ 2 * ‖a - b‖
  grw [norm_add_le, norm_add_le, norm_interaction, norm_interaction, norm_interaction]
  repeat grw [ha']
  repeat grw [hb']
  ring_nf
  rfl

private lemma interaction_continuous (m : Coupling) :
    Continuous (fun a => interaction m a a a) := by
  apply continuous_iff_continuousAt.2
  intro a
  let R := ‖a‖₊ + 1
  have hR : ‖a‖ < (R : ℝ) := by simp [R]
  have hn : closedBall (0 : State) R ∈ 𝓝 a :=
    mem_of_superset (isOpen_ball.mem_nhds (by simpa using hR)) ball_subset_closedBall
  exact (interaction_lipschitz m R).continuousOn.continuousAt hn

/-- The free propagator applied to all spin components. -/
def evolve (κ t : ℝ) (a : State) : State := fun i => free κ t (a i)

private lemma norm_evolve (κ t : ℝ) (a : State) : ‖evolve κ t a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact (norm_free κ t (a i)).trans_le (norm_le_pi_norm a i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact (norm_free κ t (a i)).symm.trans_le (norm_le_pi_norm (evolve κ t a) i)

private lemma evolve_sub (κ t : ℝ) (a b : State) :
    evolve κ t (a - b) = evolve κ t a - evolve κ t b :=
  funext fun i => free_sub κ t (a i) (b i)

lemma evolve_isometry (κ t : ℝ) : Isometry (evolve κ t) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, ← evolve_sub, norm_evolve]

lemma evolve_continuous (κ : ℝ) :
    Continuous (fun x : ℝ × State => evolve κ x.1 x.2) := by
  apply continuous_pi
  intro i
  exact (free_continuous κ).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

lemma evolve_zero (κ : ℝ) (a : State) : evolve κ 0 a = a := by
  funext i
  apply Lp.ext
  exact (coe_mulSymbol (freeSymbol κ 0) (a i)).trans
    (Eventually.of_forall fun k => by simp [freeSymbol])

lemma evolve_group (κ t s : ℝ) (a : State) :
    evolve κ t (evolve κ s a) = evolve κ (t + s) a := by
  funext i
  apply Lp.ext
  filter_upwards [coe_mulSymbol (freeSymbol κ t) (free κ s (a i)),
    coe_mulSymbol (freeSymbol κ s) (a i), coe_mulSymbol (freeSymbol κ (t + s)) (a i)]
    with k h₁ h₂ h₃
  change free κ t (free κ s (a i)) k = free κ (t + s) (a i) k
  rw [show free κ t (free κ s (a i)) k = _ from h₁, show free κ (t + s) (a i) k = _ from h₃,
    show free κ s (a i) k = _ from h₂, freeSymbol, freeSymbol, freeSymbol, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

private def evolutionOperator (κ t : ℝ) : State →L[ℝ] State :=
  ({ toFun := evolve κ t
     map_add' := fun a b => funext fun i => mulSymbol_add (freeSymbol κ t) (a i) (b i)
     map_smul' := fun c a => funext fun i => mulSymbol_smul (freeSymbol κ t) c (a i) } :
    State →ₗ[ℝ] State).mkContinuous 1 (fun a => by simp [norm_evolve])

private lemma evolutionOperator_apply (κ t : ℝ) (a : State) :
    evolutionOperator κ t a = evolve κ t a := rfl

/-! ## D. The spin-one Fourier symbol -/

/-- Fourier dipole tensor with its overall coupling removed and zero assigned at the origin. -/
def dipoleEntry (a b : Fin 3) (k : Wave) : ℝ :=
  if k = 0 then 0 else 3 * ((k a / ‖k‖) * (k b / ‖k‖)) - if a = b then 1 else 0

lemma abs_dipoleEntry_le (a b : Fin 3) (k : Wave) : |dipoleEntry a b k| ≤ 4 := by
  unfold dipoleEntry
  by_cases hk : k = 0
  · simp [hk]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h (i : Fin 3) : |k i / ‖k‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hn]
    exact (div_le_one hn).2 (PiLp.norm_apply_le k i)
  rw [ite_eq_right hk]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hprod := mul_le_mul (h a) (h b) (abs_nonneg _) zero_le_one
  split <;> norm_num <;> linarith

lemma measurable_dipoleEntry (a b : Fin 3) : Measurable (dipoleEntry a b) := by
  unfold dipoleEntry
  apply Measurable.ite (measurableSet_singleton 0)
  · exact measurable_const
  · have hcoord (i : Fin 3) : Measurable (fun k : Wave => k i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
    exact (measurable_const.mul (((hcoord a).div measurable_norm).mul
      ((hcoord b).div measurable_norm))).sub measurable_const

/-- Spin-density coupling matrix elements in the fixed spin-one representation. -/
def spinWeight (i : Spin) (q : Inputs) (a b : Fin 3) : ℂ :=
  DipolarSpinor.spinOne a i q.2.2 * DipolarSpinor.spinOne b q.1 q.2.1

/-- Contact density, spin contact and dipolar Fourier coefficients in one interaction vertex. -/
def physicalSymbol (g₀ g₁ c : ℝ) (i : Spin) (q : Inputs) (k : Wave) : ℂ :=
  (if q.1 = q.2.1 ∧ i = q.2.2 then (g₀ : ℂ) else 0) +
    ∑ a : Fin 3, ∑ b : Fin 3,
      ((if a = b then g₁ else 0) + c * dipoleEntry a b k : ℝ) * spinWeight i q a b

/-- The physical spin-one coupling with measurable and bounded momentum-transfer symbol. -/
def spinOneCoupling (g₀ g₁ c : ℝ) : Coupling := fun i q => {
  toFun := physicalSymbol g₀ g₁ c i q
  measurable := by
    unfold physicalSymbol
    apply measurable_const.add
    apply Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    apply Measurable.mul _ measurable_const
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.add (measurable_const.mul (measurable_dipoleEntry a b)))
  bound := ‖(g₀ : ℂ)‖₊ +
    ∑ a : Fin 3, ∑ b : Fin 3, (‖(g₁ : ℂ)‖₊ + 4 * ‖(c : ℂ)‖₊) * ‖spinWeight i q a b‖₊
  norm_le k := by
    unfold physicalSymbol
    simp only [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_ofNat,
      coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · split <;> simp
    · apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h : |(if a = b then g₁ else 0)| ≤ |g₁| := by split <;> simp
      nlinarith [abs_dipoleEntry_le a b k,
        mul_le_mul_of_nonneg_left (abs_dipoleEntry_le a b k) (abs_nonneg c)] }

/-! ## E. Local well-posedness -/

/-- The interaction-picture vector field on the complete space of spinor amplitudes. -/
def rhs (κ : ℝ) (m : Coupling) (t : ℝ) (a : State) : State :=
  evolve κ (-t) (interaction m (evolve κ t a) (evolve κ t a) (evolve κ t a))

private lemma rhs_continuous (κ : ℝ) (m : Coupling) (a : State) :
    Continuous (fun t => rhs κ m t a) := by
  exact (evolve_continuous κ).comp
    (continuous_neg.prodMk ((interaction_continuous m).comp
      ((evolve_continuous κ).comp (continuous_id.prodMk continuous_const))))

lemma rhs_lipschitz (κ : ℝ) (m : Coupling) (M : ℝ≥0) (t : ℝ) :
    LipschitzOnWith (3 * bound m * M ^ 2) (rhs κ m t) (closedBall (0 : State) M) := by
  have hm : MapsTo (evolve κ t) (closedBall (0 : State) M) (closedBall (0 : State) M) := by
    intro a ha
    simpa only [mem_closedBall_zero_iff, norm_evolve] using ha
  change LipschitzOnWith _ (evolve κ (-t) ∘ (fun a => interaction m a a a) ∘ evolve κ t) _
  simpa only [one_mul, mul_one] using (evolve_isometry κ (-t)).lipschitzWith.comp_lipschitzOnWith
    ((interaction_lipschitz m M).comp (evolve_isometry κ t).lipschitzWith.lipschitzOnWith hm)

lemma norm_rhs_le {κ : ℝ} {m : Coupling} {B A : ℝ≥0} {t : ℝ} {u : State}
    (hb : bound m ≤ B) (hu : u ∈ closedBall (0 : State) A) :
    ‖rhs κ m t u‖ ≤ (B : ℝ) * (A : ℝ) ^ 3 := by
  rw [rhs, norm_evolve]
  have h := mem_closedBall_zero_iff.mp hu
  grw [norm_interaction, norm_evolve, h, h, h, hb]
  ring_nf
  rfl

private lemma picard_of_bound (κ : ℝ) (m : Coupling) {B r : ℝ≥0} (hb : bound m ≤ B)
    {T : ℝ} (hT : 0 < T) (hsmall : (B : ℝ) * ((r : ℝ) + 1) ^ 3 * T ≤ 1) :
    IsPicardLindelof (rhs κ m) (tmin := -T) (tmax := T)
      ⟨0, ⟨by linarith, hT.le⟩⟩ (0 : State) (r + 1) r
      (B * (r + 1) ^ 3) (3 * bound m * (r + 1) ^ 2) := by
  constructor
  · exact fun t _ => rhs_lipschitz κ m (r + 1) t
  · exact fun x _ => (rhs_continuous κ m x).continuousOn
  · intro t _ x hx
    simpa using norm_rhs_le (κ := κ) (t := t) hb hx
  · simpa using hsmall

/-- A common local evolution exists for all initial data in a bounded Wiener ball,
and is Lipschitz in the initial spinor. -/
lemma exists_local_flow (κ : ℝ) (m : Coupling) (r : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (u : State → ℝ → State) (K : ℝ≥0),
      (∀ a ∈ closedBall (0 : State) r, u a 0 = a ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt (u a) (rhs κ m t (u a t)) t) ∧
      (∀ t ∈ Icc (-ε) ε, LipschitzOnWith K (fun a => u a t) (closedBall 0 r)) := by
  let A := r + 1
  let L := bound m * A ^ 3
  let ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : (bound m : ℝ) * ((r : ℝ) + 1) ^ 3 * ε ≤ 1 := by
    change (L : ℝ) * (1 / ((L : ℝ) + 1)) ≤ 1
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith
  have h := picard_of_bound κ m le_rfl hε hsmall
  obtain ⟨u, hu, K, hK⟩ := h.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨ε, hε, u, K, ?_, hK⟩
  intro a ha
  refine ⟨(hu a ha).1, fun t ht => ?_⟩
  exact ((hu a ha).2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma solution_unique {κ : ℝ} {m : Coupling} {u v : ℝ → State} {ε : ℝ}
    (hu : ∀ t ∈ Ioo (-ε) ε, HasDerivAt u (rhs κ m t (u t)) t)
    (hv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt v (rhs κ m t (v t)) t) (h0 : u 0 = v 0) :
    EqOn u v (Ioo (-ε) ε) := by
  intro t ht
  have htε : |t| < ε := abs_lt.mpr ht
  let r := (|t| + ε) / 2
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg t]
  have hrε : r < ε := by dsimp [r]; linarith
  have hsub : Icc (-r) r ⊆ Ioo (-ε) ε :=
    fun _ hx => ⟨(neg_lt_neg hrε).trans_le hx.1, hx.2.trans_lt hrε⟩
  have hu' : ContinuousOn u (Icc (-r) r) :=
    HasDerivAt.continuousOn fun s hs => hu s (hsub hs)
  have hv' : ContinuousOn v (Icc (-r) r) :=
    HasDerivAt.continuousOn fun s hs => hv s (hsub hs)
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'
  let M := (max Mu Mv).toNNReal
  have hM : max Mu Mv ≤ (M : ℝ) := Real.le_coe_toNNReal _
  have hmem (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      u s ∈ closedBall (0 : State) M ∧ v s ∈ closedBall (0 : State) M := by
    have hs' := Ioo_subset_Icc_self hs
    exact ⟨mem_closedBall_zero_iff.mpr ((hMu s hs').trans ((le_max_left _ _).trans hM)),
      mem_closedBall_zero_iff.mpr ((hMv s hs').trans ((le_max_right _ _).trans hM))⟩
  have hr0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  have htr : t ∈ Icc (-r) r := abs_le.mp (by dsimp [r]; linarith)
  exact ODE_solution_unique_of_mem_Icc
    (fun s _ => rhs_lipschitz κ m M s) hr0
    hu' (fun s hs => hu s (hsub (Ioo_subset_Icc_self hs))) (fun s hs => (hmem s hs).1)
    hv' (fun s hs => hv s (hsub (Ioo_subset_Icc_self hs))) (fun s hs => (hmem s hs).2) h0 htr

private lemma segmentInside {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioo (-ε) ε) :
    uIcc 0 t ⊆ Ioo (-ε) ε := by
  intro x hx
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  obtain hx | hx := (show x ∈ Icc 0 t ∨ x ∈ Icc t 0 by
    simpa [uIcc_eq_union] using hx)
  · exact ⟨h0.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  · exact ⟨ht.1.trans_le hx.1, hx.2.trans_lt h0.2⟩

lemma rhs_along_continuousOn (κ : ℝ) (m : Coupling) {s : Set ℝ} {u : ℝ → State}
    (hu : ContinuousOn u s) : ContinuousOn (fun t => rhs κ m t (u t)) s := by
  have hv := (evolve_continuous κ).continuousOn.comp (continuousOn_id.prodMk hu)
    (mapsTo_univ _ _)
  exact (evolve_continuous κ).continuousOn.comp
    (continuous_id.neg.continuousOn.prodMk ((interaction_continuous m).continuousOn.comp hv
      (mapsTo_univ _ _))) (mapsTo_univ _ _)

/-- Laboratory-frame Duhamel formulation for the full-space Fourier equation. -/
def IsMildSolutionOn (κ : ℝ) (m : Coupling) (a : State) (s : Set ℝ) (u : ℝ → State) : Prop :=
  ContinuousOn u s ∧ ∀ t ∈ s,
    u t = evolve κ t a + ∫ x in 0..t, evolve κ (t - x) (interaction m (u x) (u x) (u x))

private lemma mild_of_picard {κ : ℝ} {m : Coupling} {u : ℝ → State} {a : State} {s : Set ℝ}
    (hc : ContinuousOn u s) (hseg : ∀ t ∈ s, uIcc 0 t ⊆ s)
    (hu : ∀ t ∈ s, u t = ODE.picard (rhs κ m) 0 a u t) :
    IsMildSolutionOn κ m a s (fun t => evolve κ t (u t)) := by
  refine ⟨(evolve_continuous κ).continuousOn.comp (continuousOn_id.prodMk hc)
    (mapsTo_univ _ _), ?_⟩
  intro t ht
  have hi : IntervalIntegrable (fun s => rhs κ m s (u s)) volume 0 t :=
    ((rhs_along_continuousOn κ m hc).mono (hseg t ht)).intervalIntegrable
  calc
    evolve κ t (u t) = evolve κ t (a + ∫ s in 0..t, rhs κ m s (u s)) :=
      congrArg (evolve κ t) (hu t ht)
    _ = evolve κ t a + ∫ s in 0..t, evolve κ (t - s)
        (interaction m (evolve κ s (u s)) (evolve κ s (u s)) (evolve κ s (u s))) := by
      change evolutionOperator κ t _ = evolutionOperator κ t _ + _
      rw [map_add, ← (evolutionOperator κ t).intervalIntegral_comp_comm hi]
      simp only [evolutionOperator_apply, rhs, evolve_group, sub_eq_add_neg]

private lemma mild_of_rotating {κ : ℝ} {m : Coupling} {u : ℝ → State} {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ t ∈ Ioo (-ε) ε, HasDerivAt u (rhs κ m t (u t)) t) :
    IsMildSolutionOn κ m (u 0) (Ioo (-ε) ε) (fun t => evolve κ t (u t)) := by
  have hc := HasDerivAt.continuousOn hu
  refine mild_of_picard hc (fun _ => segmentInside hε) fun t ht => ?_
  have hseg := segmentInside hε ht
  have hi : IntervalIntegrable (fun s => rhs κ m s (u s)) volume 0 t :=
    ((rhs_along_continuousOn κ m hc).mono hseg).intervalIntegrable
  rw [ODE.picard_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hu s (hseg hs)) hi, add_sub_cancel]

set_option maxHeartbeats 1000000 in
private lemma lab_integrand_continuousOn (κ t : ℝ) (m : Coupling) {s : Set ℝ} {u : ℝ → State}
    (h : ContinuousOn u s) :
    ContinuousOn (fun x => evolve κ (t - x) (interaction m (u x) (u x) (u x))) s := by
  have ha : Continuous (fun x : ℝ => t - x) := continuous_const.sub continuous_id
  have hb : ContinuousOn (fun x => interaction m (u x) (u x) (u x)) s :=
    (interaction_continuous m).comp_continuousOn' h
  have hpair : ContinuousOn (fun x : ℝ => (t - x, interaction m (u x) (u x) (u x))) s :=
    ha.continuousOn.prodMk hb
  exact (evolve_continuous κ).comp_continuousOn' hpair

private lemma rotating_of_mild {κ : ℝ} {m : Coupling} {u : ℝ → State} {ε : ℝ} {a : State}
    (hε : 0 < ε) (hu : IsMildSolutionOn κ m a (Ioo (-ε) ε) u) :
    ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => evolve κ (-s) (u s))
      (rhs κ m t (evolve κ (-t) (u t))) t := by
  let f := fun s => evolve κ (-s) (interaction m (u s) (u s) (u s))
  have hc : ContinuousOn f (Ioo (-ε) ε) := by
    simpa [f] using (lab_integrand_continuousOn κ 0 m hu.1)
  have hopen : IsOpen (Ioo (-ε) ε) := isOpen_Ioo
  intro t ht
  have heq (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : evolve κ (-s) (u s) = a + ∫ x in 0..s, f x := by
    have hi : IntervalIntegrable
        (fun x => evolve κ (s - x) (interaction m (u x) (u x) (u x))) volume 0 s :=
      ((lab_integrand_continuousOn κ s m hu.1).mono (segmentInside hε hs)).intervalIntegrable
    rw [hu.2 s hs]
    change evolutionOperator κ (-s) _ = _
    rw [map_add, ← (evolutionOperator κ (-s)).intervalIntegral_comp_comm hi]
    simp only [evolutionOperator_apply, evolve_group, neg_add_cancel, evolve_zero, f]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by
      rw [show -s + (s - x) = -x by ring]
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) := by
    exact ContinuousOn.stronglyMeasurableAtFilter hopen hc t ht
  have hf := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (segmentInside hε ht)).intervalIntegrable) hmeas (hc.continuousAt (hopen.mem_nhds ht))
  have hdf := (hf.const_add a).congr_of_eventuallyEq
    (mem_of_superset (hopen.mem_nhds ht) fun s hs => (heq s hs))
  simpa only [rhs, f, evolve_group, add_neg_cancel, evolve_zero] using hdf

/-- The full-space contact and dipolar spin-one equation has a locally unique
mild solution for every spinor with integrable Fourier amplitudes. Any two solutions
with the same initial data agree throughout their common interval. -/
lemma exists_spinOne_solution (κ g₀ g₁ c : ℝ) (a : State) :
    ∃ ε > 0, ∃ u, IsMildSolutionOn κ (spinOneCoupling g₀ g₁ c) a (Ioo (-ε) ε) u ∧
      ∀ {δ : ℝ} {v}, 0 < δ →
        IsMildSolutionOn κ (spinOneCoupling g₀ g₁ c) a (Ioo (-δ) δ) v →
          EqOn u v (Ioo (-min ε δ) (min ε δ)) := by
  let m := spinOneCoupling g₀ g₁ c
  obtain ⟨ε, hε, F, _, hF, _⟩ := exists_local_flow κ m ‖a‖₊
  obtain ⟨hini, hder⟩ := hF a (by simp)
  let u := fun t => evolve κ t (F a t)
  have hu := mild_of_rotating hε hder
  rw [hini] at hu
  change IsMildSolutionOn κ m a (Ioo (-ε) ε) u at hu
  refine ⟨ε, hε, u, hu, ?_⟩
  intro δ v hδ hv
  have hzero {d : ℝ} {w : ℝ → State} (hd : 0 < d)
      (hw : IsMildSolutionOn κ m a (Ioo (-d) d) w) : w 0 = a := by
    simpa [evolve_zero] using hw.2 0 ⟨by linarith, hd⟩
  have hinit : evolve κ (-0) (u 0) = evolve κ (-0) (v 0) := by
    rw [hzero hε hu, hzero hδ hv]
  have interval_mono {r s : ℝ} (hrs : r ≤ s) : Ioo (-r) r ⊆ Ioo (-s) s :=
    fun _ ht => ⟨(neg_le_neg hrs).trans_lt ht.1, ht.2.trans_le hrs⟩
  intro t ht
  have heq := solution_unique
    (fun s hs => rotating_of_mild hε hu s (interval_mono (min_le_left ε δ) hs))
    (fun s hs => rotating_of_mild hδ hv s (interval_mono (min_le_right ε δ) hs)) hinit ht
  have ht' := congrArg (evolve κ t) heq
  change evolve κ t (evolve κ (-t) (u t)) = evolve κ t (evolve κ (-t) (v t)) at ht'
  simpa only [evolve_group, add_neg_cancel, evolve_zero] using ht'

/-- The full-space mild spin-one flow exists on a common interval for every bounded ball
of data and depends locally Lipschitz continuously on its initial datum. -/
lemma exists_spinOne_flow (κ g₀ g₁ c : ℝ) (r : ℝ≥0) :
    ∃ ε > 0, ∃ (flow : State → ℝ → State) (K : ℝ≥0),
      (∀ a ∈ closedBall (0 : State) r,
        IsMildSolutionOn κ (spinOneCoupling g₀ g₁ c) a (Ioo (-ε) ε) (flow a)) ∧
      ∀ t ∈ Ioo (-ε) ε, LipschitzOnWith K (fun a => flow a t) (closedBall 0 r) := by
  let m := spinOneCoupling g₀ g₁ c
  obtain ⟨ε, hε, F, K, hF, hK⟩ := exists_local_flow κ m r
  refine ⟨ε, hε, fun a t => evolve κ t (F a t), K, ?_, ?_⟩
  · intro a ha
    obtain ⟨hi, hd⟩ := hF a ha
    simpa only [hi] using mild_of_rotating hε hd
  · intro t ht
    change LipschitzOnWith K (evolve κ t ∘ fun a => F a t) _
    simpa only [one_mul] using (evolve_isometry κ t).lipschitzWith.comp_lipschitzOnWith
      (hK t ⟨ht.1.le, ht.2.le⟩)

/-! ## F. Convergence of regularized evolutions -/

lemma continuous_convolve_left (d : Amplitude) :
    Continuous (fun a => convolve a d) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖d‖₊) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← convolve_sub_left]
  simpa [mul_comm] using norm_convolution_le (a - b) d

/-- Pointwise convergence of uniformly bounded symbols gives strong convergence of every
cubic interaction on fixed input. -/
lemma tendsto_interaction_symbol {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Coupling} {m₀ : Coupling} {B : ℝ≥0} (hB : ∀ n, bound (m n) ≤ B)
    (h : ∀ i q k, Tendsto (fun n => (m n i q).toFun k) l (𝓝 ((m₀ i q).toFun k)))
    (a : State) : Tendsto (fun n => interaction (m n) a a a) l (𝓝 (interaction m₀ a a a)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_const_nhds.smul
  refine tendsto_finsetSum _ fun q _ => ?_
  apply (continuous_convolve_left (a q.2.2)).continuousAt.tendsto.comp
  exact tendsto_mulSymbol (C := B) (fun n => (symbol_bound_le _ i q).trans (hB n)) (h i q) _

private lemma tendsto_rhs {m : ℕ → Coupling} {m₀ : Coupling} {B : ℝ≥0}
    (hB : ∀ n, bound (m n) ≤ B)
    (h : ∀ i q k, Tendsto (fun n => (m n i q).toFun k) atTop (𝓝 ((m₀ i q).toFun k)))
    (κ t : ℝ) (u : State) :
    Tendsto (fun n => rhs κ (m n) t u) atTop (𝓝 (rhs κ m₀ t u)) := by
  apply (evolve_continuous κ).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
  exact tendsto_interaction_symbol hB h _

/-- A bounded trajectory on the closed existence interval in the interaction picture. -/
private structure LocalTrajectory (κ : ℝ) (m : Coupling) (a : State) (T : ℝ) (A : ℝ≥0) where
  /-- The trajectory, extended continuously to all times. -/
  path : ℝ → State
  /-- Continuity of the extended trajectory. -/
  continuous : Continuous path
  /-- The radius bound on the existence interval. -/
  mem_ball : ∀ t ∈ Icc (-T) T, path t ∈ closedBall (0 : State) A
  /-- The integral equation in the interaction picture. -/
  eq_picard : ∀ t ∈ Icc (-T) T, path t = ODE.picard (rhs κ m) 0 a path t

private lemma exists_localTrajectory (κ : ℝ) (m : Coupling) (a : State) {B : ℝ≥0}
    (hb : bound m ≤ B) {T : ℝ} (hT : 0 < T)
    (hsmall : (B : ℝ) * (‖a‖ + 1) ^ 3 * T ≤ 1) :
    Nonempty (LocalTrajectory κ m a T (‖a‖₊ + 1)) := by
  have h := picard_of_bound (r := ‖a‖₊) κ m hb hT hsmall
  have ha : a ∈ closedBall (0 : State) ‖a‖₊ := by simp
  obtain ⟨u, hu⟩ := ODE.FunSpace.exists_isFixedPt_next h ha
  refine ⟨⟨u.compProj, u.continuous_compProj,
    fun _ _ => u.compProj_mem_closedBall h.mul_max_le, fun t ht => ?_⟩⟩
  have he := (ODE.FunSpace.isFixedPt_next_iff h ha).mp hu ⟨t, ht⟩
  exact (u.compProj_of_mem ht).trans he

private lemma LocalTrajectory.mild {κ : ℝ} {m : Coupling} {a : State} {T : ℝ} {A : ℝ≥0}
    (u : LocalTrajectory κ m a T A) (hT : 0 < T) :
    IsMildSolutionOn κ m a (Icc (-T) T) (fun t => evolve κ t (u.path t)) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  exact mild_of_picard u.continuous.continuousOn (fun _ => uIcc_subset_Icc h0) u.eq_picard

private lemma trajectory_dist_le {κ : ℝ} {m m₀ : Coupling} {a : State} {T : ℝ} {A : ℝ≥0}
    (u : LocalTrajectory κ m a T A) (v : LocalTrajectory κ m₀ a T A) (hT : 0 < T)
    (hK : (3 * (bound m : ℝ) * (A : ℝ) ^ 2) * T ≤ 1 / 2) :
    ∀ t ∈ Icc (-T) T, dist (u.path t) (v.path t) ≤
      2 * ∫ s in Icc (-T) T, dist (rhs κ m s (v.path s)) (rhs κ m₀ s (v.path s)) := by
  let K : ℝ≥0 := 3 * bound m * A ^ 2
  let S := Icc (-T) T
  let Δ := fun t => dist (u.path t) (v.path t)
  let f := fun s => rhs κ m s (u.path s) - rhs κ m s (v.path s)
  let g := fun s => rhs κ m s (v.path s) - rhs κ m₀ s (v.path s)
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith, hT.le⟩
  obtain ⟨tₘ, htₘ, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (u.continuous.dist v.continuous).continuousOn
  have hsub : uIcc 0 tₘ ⊆ S := uIcc_subset_Icc h0 htₘ
  have hf : ContinuousOn f S :=
    (rhs_along_continuousOn κ m u.continuous.continuousOn).sub
      (rhs_along_continuousOn κ m v.continuous.continuousOn)
  have hg : ContinuousOn g S :=
    (rhs_along_continuousOn κ m v.continuous.continuousOn).sub
      (rhs_along_continuousOn κ m₀ v.continuous.continuousOn)
  have hfu : IntervalIntegrable (fun s => rhs κ m s (u.path s)) volume 0 tₘ :=
    ((rhs_along_continuousOn κ m u.continuous.continuousOn).mono hsub).intervalIntegrable
  have hfv : IntervalIntegrable (fun s => rhs κ m₀ s (v.path s)) volume 0 tₘ :=
    ((rhs_along_continuousOn κ m₀ v.continuous.continuousOn).mono hsub).intervalIntegrable
  have hsplit : Δ tₘ = ‖(∫ s in 0..tₘ, f s) + (∫ s in 0..tₘ, g s)‖ := by
    rw [← intervalIntegral.integral_add (hf.mono hsub).intervalIntegrable
      (hg.mono hsub).intervalIntegrable]
    have heq (s : ℝ) : f s + g s = rhs κ m s (u.path s) - rhs κ m₀ s (v.path s) := by
      simp [f, g]
    simp_rw [heq]
    rw [intervalIntegral.integral_sub hfu hfv]
    simp only [Δ, u.eq_picard tₘ htₘ, v.eq_picard tₘ htₘ, ODE.picard_apply, dist_eq_norm,
      add_sub_add_left_eq_sub]
  have hF : ‖∫ s in 0..tₘ, f s‖ ≤ ((K : ℝ) * Δ tₘ) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (K : ℝ) * Δ tₘ) fun s hs => ?_).trans ?_
    · have hs' := hsub (uIoc_subset_uIcc hs)
      change ‖f s‖ ≤ (K : ℝ) * Δ tₘ
      rw [show ‖f s‖ = dist (rhs κ m s (u.path s)) (rhs κ m s (v.path s)) by
        rw [dist_eq_norm]]
      exact ((rhs_lipschitz κ m A s).dist_le_mul _ (u.mem_ball s hs') _
        (v.mem_ball s hs')).trans (mul_le_mul_of_nonneg_left (hmax hs') K.2)
    · simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr htₘ) (mul_nonneg K.2 dist_nonneg)
  have hG : ‖∫ s in 0..tₘ, g s‖ ≤ ∫ s in S, ‖g s‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set (hg.norm.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ => norm_nonneg _) (ae_of_all _ (uIoc_subset_uIcc.trans hsub)))
  have hK' : (K : ℝ) * T ≤ 1 / 2 := by exact_mod_cast hK
  have hD : Δ tₘ ≤ ((K : ℝ) * Δ tₘ) * T + ∫ s in S, ‖g s‖ :=
    hsplit.le.trans ((norm_add_le _ _).trans (add_le_add hF hG))
  have hprod := mul_le_mul_of_nonneg_right hK' (by exact dist_nonneg : 0 ≤ Δ tₘ)
  rw [mul_right_comm (K : ℝ) T (Δ tₘ)] at hprod
  intro t ht
  refine (hmax ht).trans ?_
  change Δ tₘ ≤ 2 * ∫ s in S, _
  simp_rw [dist_eq_norm]
  change Δ tₘ ≤ 2 * ∫ s in S, ‖g s‖
  linarith

/-- Uniform convergence on a common local time interval for pointwise convergent,
uniformly bounded momentum-transfer multipliers. All trajectories solve their respective
laboratory-frame Duhamel equations and start at the same spinor. -/
lemma exists_mildSolutions_tendstoUniformlyOn (κ : ℝ) (a : State) {m : ℕ → Coupling}
    {m₀ : Coupling} {C : ℝ≥0} (hC : ∀ n i q, (m n i q).bound ≤ C)
    (h : ∀ i q k, Tendsto (fun n => (m n i q).toFun k) atTop (𝓝 ((m₀ i q).toFun k))) :
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℕ → ℝ → State),
      IsMildSolutionOn κ m₀ a (Icc (-T) T) u ∧
      (∀ n, IsMildSolutionOn κ (m n) a (Icc (-T) T) (v n)) ∧
      TendstoUniformlyOn v u atTop (Icc (-T) T) := by
  classical
  let A : ℝ≥0 := ‖a‖₊ + 1
  let B : ℝ≥0 := bound m₀ + ∑ _ : Spin, ∑ _ : Inputs, C
  let L : ℝ := (B : ℝ) * (A : ℝ) ^ 3
  let K : ℝ := 3 * (B : ℝ) * (A : ℝ) ^ 2
  let T : ℝ := 1 / (2 * (L + K + 1))
  let S := Icc (-T) T
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hSmallL : L * T ≤ 1 := by
    dsimp only [T]
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith
  have hSmallK : K * T ≤ 1 / 2 := by
    dsimp only [T]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  have hB₀ : bound m₀ ≤ B := by dsimp [B]; exact le_self_add
  have hB (n : ℕ) : bound (m n) ≤ B :=
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => hC n i q).trans le_add_self
  have hsmall : (B : ℝ) * (‖a‖ + 1) ^ 3 * T ≤ 1 := by simpa [L, A] using hSmallL
  let u := (exists_localTrajectory κ m₀ a hB₀ hT hsmall).some
  let v := fun n => (exists_localTrajectory κ (m n) a (hB n) hT hsmall).some
  refine ⟨T, hT, fun t => evolve κ t (u.path t), fun n t => evolve κ t ((v n).path t),
    u.mild hT, fun n => (v n).mild hT, ?_⟩
  let f := fun n s => dist (rhs κ (m n) s (u.path s)) (rhs κ m₀ s (u.path s))
  have hD : Tendsto (fun n => ∫ s in S, f n s) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in S, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict S) (F := f) (f := fun _ => 0) (fun _ => 2 * L) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      exact continuous_dist.comp_continuousOn
        ((rhs_along_continuousOn κ (m n) u.continuous.continuousOn).prodMk
          (rhs_along_continuousOn κ m₀ u.continuous.continuousOn))
    · refine Eventually.of_forall fun n => (ae_restrict_iff' measurableSet_Icc).2 ?_
      exact ae_of_all _ fun t ht => by
        change ‖dist (rhs κ (m n) t (u.path t)) (rhs κ m₀ t (u.path t))‖ ≤ 2 * L
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by
          simpa only [two_mul] using
            add_le_add (norm_rhs_le (κ := κ) (t := t) (hB n) (u.mem_ball t ht))
              (norm_rhs_le (κ := κ) (t := t) hB₀ (u.mem_ball t ht)))
    · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    · exact ae_of_all _ fun t => tendsto_iff_dist_tendsto_zero.1 (tendsto_rhs hB h κ t (u.path t))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hD.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with n hn
  intro t ht
  rw [(evolve_isometry κ t).dist_eq, dist_comm]
  refine (trajectory_dist_le (v n) u hT ?_ t ht).trans_lt ?_
  · refine le_trans ?_ hSmallK
    have hnB : (bound (m n) : ℝ) ≤ B := by exact_mod_cast hB n
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB (by norm_num))
        (sq_nonneg (A : ℝ))) hT.le
  · change 2 * (∫ s in S, f n s) < ε
    linarith

/-- The spin-one momentum-transfer cutoff leaves the contact interactions intact
and switches off the dipolar term outside the momentum ball of radius `N`. -/
def spinOneCutoff (g₀ g₁ c : ℝ) (N : ℕ) : Coupling := fun i q =>
  let full := spinOneCoupling g₀ g₁ c i q
  let contact := spinOneCoupling g₀ g₁ 0 i q
  { toFun := fun k => if ‖k‖ ≤ (N : ℝ) then full.toFun k else contact.toFun k
    measurable := Measurable.ite (measurableSet_le measurable_norm measurable_const)
      full.measurable contact.measurable
    bound := max full.bound contact.bound
    norm_le := fun k => by
      split
      · exact (full.norm_le k).trans (le_max_left _ _)
      · exact (contact.norm_le k).trans (le_max_right _ _) }

/-- The mild flows with dipolar momentum cutoffs converge uniformly in time in
the Fourier Wiener norm, on a single local interval for all cutoff radii. -/
lemma exists_spinOne_cutoffSolutions (κ g₀ g₁ c : ℝ) (a : State) :
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℕ → ℝ → State),
      IsMildSolutionOn κ (spinOneCoupling g₀ g₁ c) a (Icc (-T) T) u ∧
      (∀ n, IsMildSolutionOn κ (spinOneCutoff g₀ g₁ c n) a (Icc (-T) T) (v n)) ∧
      TendstoUniformlyOn v u atTop (Icc (-T) T) := by
  classical
  apply exists_mildSolutions_tendstoUniformlyOn (C :=
    bound (spinOneCoupling g₀ g₁ c) + bound (spinOneCoupling g₀ g₁ 0))
  · intro n i q
    change max _ _ ≤ _
    exact max_le ((symbol_bound_le (spinOneCoupling g₀ g₁ c) i q).trans le_self_add)
      ((symbol_bound_le (spinOneCoupling g₀ g₁ 0) i q).trans le_add_self)
  · intro i q k
    obtain ⟨N, hN⟩ := exists_nat_ge ‖k‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hkn : ‖k‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    simp only [spinOneCutoff, ite_eq_left hkn]

open scoped BoundedContinuousFunction FourierTransform

/-- Momentum convolution by an integrable kernel acts as pointwise multiplication in position. -/
lemma inverse_convolve (v a : Amplitude) (x : Wave) :
    𝓕⁻ (convolve v a : Wave → ℂ) x = 𝓕⁻ (v : Wave → ℂ) x * 𝓕⁻ (a : Wave → ℂ) x := by
  simp only [Real.fourierInv_eq_fourier_neg]
  rw [Real.fourier_congr_ae (coe_convolve v a) (-x)]
  exact Real.fourier_mul_convolution_eq (integrableAmplitude v) (integrableAmplitude a) _

/-- A reflected and conjugated momentum amplitude reconstructs the complex conjugate field. -/
lemma inverse_reflect (a : Amplitude) (x : Wave) :
    𝓕⁻ (reflect a : Wave → ℂ) x = conj (𝓕⁻ (a : Wave → ℂ) x) := by
  rw [Real.fourierInv_congr_ae (coe_reflect a) x, Real.fourierInv_eq', Real.fourierInv_eq',
    ← integral_conj]
  rw [← integral_neg_eq_self (fun k : Wave =>
    Complex.exp ((2 * Real.pi * inner ℝ k x : ℝ) * Complex.I) • conj (a (-k)))]
  apply integral_congr_ae
  filter_upwards with k
  have h₂ : (starRingEnd ℂ) 2 = 2 := by norm_num [map_ofNat]
  simp [inner_neg_left, ← Complex.exp_conj, smul_eq_mul, h₂]

/-- Inverse Fourier reconstruction of the three spin components as bounded continuous fields. -/
def spatialSpinor : State →L[ℂ] (Spin → Wave →ᵇ ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (Real.Lp.fourierTransformInvCLM Wave ℂ).comp (ContinuousLinearMap.proj i)

lemma spatialSpinor_apply (v : State) (i : Spin) (x : Wave) :
    spatialSpinor v i x = 𝓕⁻ (v i : Wave → ℂ) x := by
  simp [spatialSpinor]

/-- Removing the dipolar momentum cutoff gives uniform convergence of the reconstructed
spinor on the common time interval, simultaneously over all positions and all components. -/
lemma exists_spinOne_spatial_cutoff_limit (κ g₀ g₁ c : ℝ) (a : State) :
    ∃ T > 0, ∃ (u : ℝ → State) (v : ℕ → ℝ → State),
      IsMildSolutionOn κ (spinOneCoupling g₀ g₁ c) a (Icc (-T) T) u ∧
      (∀ n, IsMildSolutionOn κ (spinOneCutoff g₀ g₁ c n) a (Icc (-T) T) (v n)) ∧
      TendstoUniformlyOn (fun n t => spatialSpinor (v n t))
        (fun t => spatialSpinor (u t)) atTop (Icc (-T) T) := by
  obtain ⟨T, hT, u, v, hu, hv, h⟩ := exists_spinOne_cutoffSolutions κ g₀ g₁ c a
  exact ⟨T, hT, u, v, hu, hv, spatialSpinor.uniformContinuous.comp_tendstoUniformlyOn h⟩

end ColdAtoms.DipolarEuclidean
