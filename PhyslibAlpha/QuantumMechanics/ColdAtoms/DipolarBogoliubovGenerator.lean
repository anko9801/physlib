/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFloquetExpansion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The continuum interaction Hessian on ordinary L² amplitudes

Plancherel and bounded position multipliers give the physical real-linear response.

## i. Overview

A density pair enters a contact or dipolar Fourier multiplier before multiplication by
the third spin component. Differentiating this cubic in the real direction of a spinor
produces both particle and hole terms. Bounded background amplitudes and bounded frozen
mean fields let the derivative extend to every square-integrable perturbation.

## ii. Key results

- `cubic_derivative` differentiates the full spinor force in the ordinary L² norm.
- `spinOne_derivative` specializes this construction to both contact and dipolar coupling.
- `periodMap_of_laboratory` reconstructs the return from the free frame and the Hessian on
  a dense family of strong initial data.
- `spectrum_of_background` tests full spectral membership and `zero_notMem_spectrum` excludes zero.

## iii. Table of contents

- A. Multipliers and density pairs
- B. Differentiation on general backgrounds
- C. Propagation in the free frame

## iv. References

- Y. Kawaguchi and M. Ueda, *Spinor Bose–Einstein condensates*, https://arxiv.org/abs/1001.2072
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarBogoliubovGenerator

open MeasureTheory DipolarEuclidean DipolarFloquetResolvent
open scoped ENNReal FourierTransform NNReal Topology

/-- A single spatial spin amplitude in ordinary L². -/
abbrev Amp := Wave →₂[(volume : Measure Wave)] ℂ

/-- An essentially bounded position- or momentum-space coefficient. -/
abbrev Bdd := Lp ℂ ∞ (volume : Measure Wave)

/-! ## A. Multipliers and density pairs -/

/-- Pointwise multiplication of a bounded coefficient and an ordinary amplitude. -/
def mult : Bdd →L[ℝ] Amp →L[ℝ] Amp :=
  (ContinuousLinearMap.mul ℝ ℂ).holderL volume ∞ 2 2

lemma mult_ae (f : Bdd) (a : Amp) : ⇑(mult f a) =ᵐ[volume] fun k => f k * a k :=
  (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder f a

/-- Complex conjugation on bounded coefficients. -/
def barB : Bdd →L[ℝ] Bdd := Complex.conjCLE.toContinuousLinearMap.compLpL ∞ volume

/-- Complex conjugation on square-integrable amplitudes. -/
def barA : Amp →L[ℝ] Amp := Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

lemma symbol_mem (m : Symbol) : MemLp m.toFun ∞ volume :=
  memLp_top_of_bound m.measurable.aestronglyMeasurable m.bound (ae_of_all _ m.norm_le)

/-- Apply the transfer-momentum symbol to a spatial density by Plancherel conjugation. -/
def transfer (m : Symbol) : Amp →L[ℝ] Amp :=
  let F := Lp.fourierTransformₗᵢ Wave ℂ
  (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((mult ((symbol_mem m).toLp _)).comp
      (F.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))

/-- Fourier representation of the transfer on ordinary L² amplitudes. -/
lemma transfer_hat (m : Symbol) (u : Amp) :
    ⇑(𝓕 (transfer m u) : Amp) =ᵐ[volume] fun k => m.toFun k * (𝓕 u : Amp) k := by
  let b := (symbol_mem m).toLp m.toFun
  change ⇑(𝓕 (𝓕⁻ (mult b (𝓕 u)) : Amp) : Amp) =ᵐ[volume] _
  rw [FourierTransform.fourier_fourierInv_eq]
  filter_upwards [mult_ae b (𝓕 u), (symbol_mem m).coeFn_toLp] with k h₁ h₂
  rw [h₁, h₂]

lemma transfer_norm_le (m : Symbol) (v : Amp) : ‖transfer m v‖ ≤ m.bound * ‖v‖ := by
  let b := (symbol_mem m).toLp m.toFun
  change ‖(Lp.fourierTransformₗᵢ Wave ℂ).symm (mult b ((Lp.fourierTransformₗᵢ Wave ℂ) v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  conv_rhs => rw [← (Lp.fourierTransformₗᵢ Wave ℂ).norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_ae b ((Lp.fourierTransformₗᵢ Wave ℂ) v), (symbol_mem m).coeFn_toLp]
    with k he hm
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm ▸ m.norm_le k) (norm_nonneg _)

/-- Self-consistent L² mean field produced by one pair of spin amplitudes. -/
def pairField (m : Symbol) (b : Bdd) (a : Amp) : Amp := transfer m (mult (barB b) a)

/-- Three-component Hamiltonian interaction force in physical position coordinates. -/
def cubic (m : Coupling) (b : Spin → Bdd) (a : X) : X := fun i =>
  ∑ q : Inputs, mult (b q.2.2) (pairField (m i q) (b q.1) (a q.2.1))

/-! ## B. Differentiation on general backgrounds -/

/-- Real-linear contribution of one spin vertex to the Hessian. The frozen mean
field acts on the last spin, and the other two perturbations change the density pair. -/
def vertexDerivative (m : Symbol) (b : Spin → Bdd) (frozen : Bdd) (q : Inputs) :
    X →L[ℝ] Amp :=
  let proj (j : Spin) : X →L[ℝ] Amp := ContinuousLinearMap.proj j
  (mult frozen).comp (proj q.2.2) + (mult (b q.2.2)).comp ((transfer m).comp
    ((mult (barB (b q.1))).comp (proj q.2.1) + (mult (b q.2.1)).comp (barA.comp (proj q.1))))

/-- Bounded real-linear Hessian of the general cubic spinor force on the full L² space. -/
def hessian (m : Coupling) (b : Spin → Bdd) (frozen : Spin → Inputs → Bdd) : X →L[ℝ] X :=
  ContinuousLinearMap.pi fun i => ∑ q : Inputs, vertexDerivative (m i q) b (frozen i q) q

private lemma mult_swap {b c : Bdd} {u v : Amp} (hb : ⇑b =ᵐ[volume] ⇑u)
    (hc : ⇑c =ᵐ[volume] ⇑v) : mult b v = mult c u := by
  apply Lp.ext
  filter_upwards [mult_ae b v, mult_ae c u, hb, hc] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_comm]

private lemma bar_match {b : Bdd} {v : Amp} (hb : ⇑b =ᵐ[volume] ⇑v) :
    ⇑(barB b) =ᵐ[volume] ⇑(barA v) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL b,
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL v, hb] with k h₁ h₂ he
  exact h₁.trans ((congrArg _ he).trans h₂.symm)

private lemma mult_smul_right (z : ℂ) (b : Bdd) (u : Amp) : mult b (z • u) = z • mult b u := by
  apply Lp.ext
  filter_upwards [mult_ae b (z • u), Lp.coeFn_smul z u, Lp.coeFn_smul z (mult b u),
    mult_ae b u] with k h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, smul_eq_mul, mul_left_comm]

private lemma barA_smul (z : ℂ) (u : Amp) : barA (z • u) = (star z) • barA u := by
  apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (z • u),
    Lp.coeFn_smul z u, Lp.coeFn_smul (star z) (barA u),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u] with k h₁ h₂ h₃ h₄
  rw [h₃]
  simpa [barA, h₂, h₄, smul_eq_mul] using h₁

/-- Acting on the gauge direction differentiates only the overall phase of the cubic.
The two variations of the density pair cancel, including for nonlocal multipliers. -/
lemma hessian_phase (m : Coupling) (b : Spin → Bdd) (u : X) (f : Spin → Inputs → Bdd)
    (hs : ∀ j, ⇑(b j) =ᵐ[volume] ⇑(u j))
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (m i q) (b q.1) (u q.2.1))) :
    hessian m b f (Complex.I • u) = Complex.I • cubic m b u := by
  funext i
  change (∑ q : Inputs, vertexDerivative (m i q) b (f i q) q) (Complex.I • u) =
    Complex.I • ∑ q : Inputs, _
  rw [sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [vertexDerivative, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, barA_smul, mult_smul_right]
  rw [mult_swap (hs q.2.1) (bar_match (hs q.1)), mult_swap (hf i q) (hs q.2.2)]
  simp

private lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun r : ℝ => x + r • y) y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x

set_option maxHeartbeats 800000 in
/-- Differentiate the cubic along a curved family of bounded square-integrable amplitudes.
The bounded representatives and their derivatives agree with their L² counterparts a.e. -/
lemma cubic_path_derivative (m : Coupling) {b : ℝ → Spin → Bdd} {u : ℝ → X}
    {n : ℝ} {e : Spin → Bdd} {v : X}
    (hb : ∀ j, HasDerivAt (fun s => b s j) (e j) n)
    (hu : ∀ j, HasDerivAt (fun s => u s j) (v j) n)
    (hs : ∀ j, ⇑(b n j) =ᵐ[volume] ⇑(u n j)) (he : ∀ j, ⇑(e j) =ᵐ[volume] ⇑(v j))
    (f : Spin → Inputs → Bdd)
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (m i q) (b n q.1) (u n q.2.1))) :
    HasDerivAt (fun r => cubic m (b r) (u r)) (hessian m (b n) f v) n := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun r : ℝ => ∑ q : Inputs, _) ((∑ q : Inputs,
    vertexDerivative (m i q) (b n) (f i q) q) v) n
  rw [sum_apply]
  apply HasDerivAt.fun_sum
  intro q _
  have bra := barB.hasFDerivAt.comp_hasDerivAt n (hb q.1)
  have pair := mult.hasDerivAt_of_bilinear (fun _ => bra)
    (fun _ => hu q.2.1)
  have field := (transfer (m i q)).hasFDerivAt.comp_hasDerivAt n pair
  apply (mult.hasDerivAt_of_bilinear (fun _ => hb q.2.2)
    (fun _ => field)).congr_deriv
  simp only [Function.comp_apply, vertexDerivative,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hlast := mult_swap (he q.2.2) (hf i q)
  unfold pairField at hlast
  rw [mult_swap (bar_match (he q.1)) (hs q.2.1), hlast, add_comm]

/-- Differentiate the nonlinear continuum Hamiltonian force in L² while allowing arbitrary
bounded square-integrable directions. Agreement of bounded and L² representatives holds
almost everywhere, including for the frozen fields obtained with the physical multiplier. -/
lemma cubic_derivative (m : Coupling) (b e : Spin → Bdd) (u v : X)
    (hs : ∀ j, ⇑(b j) =ᵐ[volume] ⇑(u j)) (he : ∀ j, ⇑(e j) =ᵐ[volume] ⇑(v j))
    (f : Spin → Inputs → Bdd)
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (m i q) (b q.1) (u q.2.1))) :
    HasDerivAt (fun r : ℝ => cubic m (fun j => b j + r • e j) (fun j => u j + r • v j))
      (hessian m b f v) 0 := by
  simpa using cubic_path_derivative m (b := fun r j => b j + r • e j)
    (u := fun r j => u j + r • v j) (fun j => line_deriv (b j) (e j))
    (fun j => line_deriv (u j) (v j)) (by simpa using hs) he f (by simpa using hf)

/-- The derivative includes both contact interactions and the complete dipolar tensor. -/
lemma spinOne_derivative (g₀ g₁ c : ℝ) (b e : Spin → Bdd) (u v : X)
    (hs : ∀ j, ⇑(b j) =ᵐ[volume] ⇑(u j)) (he : ∀ j, ⇑(e j) =ᵐ[volume] ⇑(v j))
    (f : Spin → Inputs → Bdd)
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (spinOneCoupling g₀ g₁ c i q) (b q.1) (u q.2.1))) :
    HasDerivAt (fun r : ℝ => cubic (spinOneCoupling g₀ g₁ c)
      (fun j => b j + r • e j) (fun j => u j + r • v j))
      (hessian (spinOneCoupling g₀ g₁ c) b f v) 0 :=
  cubic_derivative _ b e u v hs he f hf

/-! ## C. Propagation in the free frame -/

open DipolarFloquetExpansion

/-- Time-dependent bounded background components and self-consistent field coefficients.
The free frame sends initial amplitude coordinates to the position representation at time
`t`. Its two actions may be strongly continuous without being norm-continuous. -/
structure Background where
  /-- Transfer symbols of the cubic interaction. -/
  m : Coupling
  /-- Components of the background spinor. -/
  b : ℝ → Spin → Bdd
  /-- Mean fields multiplying the perturbation on the third spin leg. -/
  f : ℝ → Spin → Inputs → Bdd
  /-- Background amplitudes vary continuously in the essential supremum norm. -/
  b_cont : ∀ i, Continuous (fun t => b t i)
  /-- Mean fields vary continuously in the essential supremum norm. -/
  f_cont : ∀ i q, Continuous (fun t => f t i q)
  /-- Unperturbed one-body evolution and change of representation. -/
  frame : ℝ → X ≃L[ℂ] X
  /-- Joint continuity in time and input in the laboratory frame. -/
  forward : Continuous (fun p : ℝ × X => frame p.1 p.2)
  /-- Joint continuity of transport back to initial coordinates. -/
  backward : Continuous (fun p : ℝ × X => (frame p.1).symm p.2)

/-- Interaction-picture BdG generator, including the Schrödinger factor. -/
def inFrame (a : Background) (t : ℝ) : X →L[ℝ] X :=
  ((a.frame t).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (((-Complex.I) • hessian a.m (a.b t) (a.f t)).comp
      ((a.frame t).toContinuousLinearMap.restrictScalars ℝ))

private lemma hessian_action (a : Background) :
    Continuous (fun p : ℝ × X => hessian a.m (a.b p.1) (a.f p.1) p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : ℝ × X => (∑ q : Inputs,
    vertexDerivative (a.m i q) (a.b p.1) (a.f p.1 i q) q) p.2)
  simp only [sum_apply, vertexDerivative, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.proj_apply]
  have hb (j : Spin) := (a.b_cont j).comp (continuous_fst (X := ℝ) (Y := X))
  have hf (q : Inputs) := (a.f_cont i q).comp (continuous_fst (X := ℝ) (Y := X))
  fun_prop (disch := assumption)

lemma frame_cont (a : Background) : Continuous (fun p : ℝ × X => inFrame a p.1 p.2) := by
  have h := (hessian_action a).comp (continuous_fst.prodMk a.forward)
  change Continuous (fun p : ℝ × X => (a.frame p.1).symm
    ((-Complex.I) • hessian a.m (a.b p.1) (a.f p.1) (a.frame p.1 p.2)))
  exact a.backward.comp (continuous_fst.prodMk (h.const_smul (-Complex.I)))

lemma frame_bound (a : Background) (P : ℝ) :
    ∃ K : ℝ, ∀ t : Set.Icc 0 P, ‖inFrame a t‖ ≤ K := by
  apply banach_steinhaus
  intro x
  have h := (frame_cont a).comp (continuous_id.prodMk (continuous_const (y := x)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
    (s := Set.Icc 0 P)
  exact ⟨K, fun t => hK t t.2⟩

/-- Bounded generator obtained from the continuum Hessian and a free propagation frame.
Uniform boundedness on each finite period follows from Banach–Steinhaus. -/
def Background.generator (a : Background) {P : ℝ} (hP : 0 < P) : Generator P where
  positive := hP
  A := inFrame a
  continuous_action := frame_cont a
  bound := (frame_bound a P).choose.toNNReal
  norm_le t ht := ((frame_bound a P).choose_spec ⟨t, ht⟩).trans (Real.le_coe_toNNReal _)

/-- Restore the final laboratory frame, return to initial coordinates and remove the phase. -/
def Background.restore (a : Background) (P : ℝ) (ζ : ℂ) : X →L[ℝ] X :=
  (star ζ) • (((a.frame P).trans (a.frame 0).symm).toContinuousLinearMap.restrictScalars ℝ)

/-- Dyson return in the original amplitude coordinates, with the background phase removed. -/
def Background.periodMap (a : Background) {P : ℝ} (hP : 0 < P) (ζ : ℂ) : X →L[ℝ] X :=
  endpoint (a.generator hP) (a.restore P ζ)

/-- Differentiate a strong laboratory trajectory in the moving frame. Only the free
orbit through its instantaneous amplitude needs a derivative. Strong continuity of
the inverse frame transports the remaining difference quotient. -/
lemma transport_derivative (a : Background) {u : ℝ → X} {t : ℝ} {y w : X}
    (hu : HasDerivAt u y t)
    (hf : HasDerivAt (fun s => a.frame s ((a.frame t).symm (u t))) w t) :
    HasDerivAt (fun s => (a.frame s).symm (u s)) ((a.frame t).symm (y - w)) t := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hu.sub hf)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc := a.backward.continuousAt (x := (t, y - w))
  have ht : Filter.Tendsto id (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  apply (hc.tendsto.comp (ht.prodMk_nhds h)).congr
  intro s
  simp only [Function.comp_apply, id_eq, slope_def_module, Pi.sub_apply,
    ContinuousLinearEquiv.apply_symm_apply, sub_self, sub_zero]
  exact (((a.frame s).symm.toContinuousLinearMap.restrictScalars ℝ).map_smul _ _).trans
    (by simp)

private lemma path_of_deriv (a : Background) {P : ℝ} (hP : 0 < P) {v : ℝ → X}
    (hv : ∀ t ∈ Set.Icc 0 P, HasDerivAt v (inFrame a t (v t)) t) :
    ∃ w : Path P, w = ContinuousMap.const _ (v 0) + volterra (a.generator hP) w ∧
      w ⟨P, hP.le, le_rfl⟩ = v P := by
  let w : Path P := ⟨fun t => v t, continuousOn_iff_continuous_domRestrict.mp
    (fun t ht => (hv t ht).continuousAt.continuousWithinAt)⟩
  refine ⟨w, ?_, rfl⟩
  apply ContinuousMap.ext
  intro t
  change v t = v 0 + ∫ s in 0..(t : ℝ), inFrame a s (liftPath (a.generator hP) w s)
  have hI {s} (hs : s ∈ Set.uIcc 0 (t : ℝ)) : s ∈ Set.Icc 0 P := by
    rw [Set.uIcc_of_le t.2.1] at hs
    exact ⟨hs.1, hs.2.trans t.2.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := v) (a := 0) (b := (t : ℝ))
    (f' := fun s => inFrame a s (liftPath (a.generator hP) w s)) (fun s hs => by
      rw [liftPath, Set.IccExtend_of_mem _ _ (hI hs)]
      change HasDerivAt v (inFrame a s (v s)) s
      exact hv s (hI hs))
    ((integrand_cont (a.generator hP) w).intervalIntegrable _ _)
  rw [h, add_sub_cancel]

/-- The continuum period map propagates any single strong variational path. -/
lemma Background.periodMap_of_deriv (a : Background) {P : ℝ} (hP : 0 < P) (ζ : ℂ) {v : ℝ → X}
    (hv : ∀ t ∈ Set.Icc 0 P, HasDerivAt v (inFrame a t (v t)) t) :
    a.periodMap hP ζ (v 0) = a.restore P ζ (v P) := by
  obtain ⟨w, he, hw⟩ := path_of_deriv a hP hv
  rw [(path_eq_series ..).mp he] at hw
  exact congrArg (a.restore P ζ) hw

/-- The series reconstructs the strong differential return provided the initial records
are dense and differentiating each transported strong path yields the continuum Hessian.
The differential path is required only on the observed period. -/
lemma periodMap_of_strong {d ψ ζ P} (a : Background) (hP : 0 < P)
    (hd : Dense (Prod.fst '' strongReturns d ψ P ζ))
    (hp : ∀ p ∈ strongReturns d ψ P ζ, ∃ v : ℝ → X, v 0 = p.1 ∧
      a.restore P ζ (v P) = p.2 ∧
      ∀ t ∈ Set.Icc 0 P, HasDerivAt v (inFrame a t (v t)) t) :
    IsReturn d ψ P ζ (a.periodMap hP ζ) := by
  apply return_of_picture _ _ hd
  intro p hm
  obtain ⟨v, h₀, h₁, hv⟩ := hp p hm
  obtain ⟨w, he, hw⟩ := path_of_deriv a hP hv
  exact ⟨w, h₀ ▸ he, by rw [hw, h₁]⟩

/-- A laboratory-frame criterion for the physical return. On each strong test trajectory
the free orbit contributes the same unbounded one-body term `w` as the laboratory
equation. Their difference is the bounded interaction Hessian. -/
lemma periodMap_of_laboratory {d ψ ζ P} (a : Background) (hP : 0 < P)
    (hd : Dense (Prod.fst '' strongReturns d ψ P ζ))
    (hp : ∀ p ∈ strongReturns d ψ P ζ, ∃ u : ℝ → X,
      (a.frame 0).symm (u 0) = p.1 ∧ a.restore P ζ ((a.frame P).symm (u P)) = p.2 ∧
      ∀ t ∈ Set.Icc 0 P, ∃ w : X,
        HasDerivAt (fun s => a.frame s ((a.frame t).symm (u t))) w t ∧
        HasDerivAt u (w + (-Complex.I) • hessian a.m (a.b t) (a.f t) (u t)) t) :
    IsReturn d ψ P ζ (a.periodMap hP ζ) := by
  apply periodMap_of_strong _ _ hd
  intro p hm
  obtain ⟨u, h₀, h₁, h⟩ := hp p hm
  refine ⟨fun t => (a.frame t).symm (u t), h₀, h₁, fun t ht => ?_⟩
  obtain ⟨w, hw, hu⟩ := h t ht
  simpa [inFrame] using transport_derivative a hu hw

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Backwards propagation and the inverse frame give an invertible continuum return. -/
lemma Background.isUnit_periodMap (a : Background) {P : ℝ} (hP : 0 < P) {ζ : ℂ} (hζ : ζ ≠ 0) :
    IsUnit (a.periodMap hP ζ) := by
  have hz : IsUnit (star ζ) := isUnit_iff_ne_zero.mpr (by simpa using hζ)
  have hR : Function.Bijective (a.restore P ζ) :=
    (hz.smul_bijective (α := ℂ) (β := X)).comp ((a.frame P).trans (a.frame 0).symm).bijective
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr (hR.comp (endpoint_bijective (a.generator hP)))

/-- Zero is excluded from the entire Floquet spectrum for every nonzero background
phase. This uses backwards propagation on the continuum, including on nonmodal data. -/
lemma zero_notMem_spectrum (a : Background) {P : ℝ} (hP : 0 < P) {ζ : ℂ} (hζ : ζ ≠ 0) :
    0 ∉ spectrum ℂ (doubled (a.periodMap hP ζ)) := by
  rw [mem_spectrum_iff, not_not]
  have he : pencil (a.periodMap hP ζ) 0 = (a.periodMap hP ζ) ^ 2 := by
    ext1 x
    simp [pencil, sq]
  rw [he]
  exact (a.isUnit_periodMap hP hζ).pow 2

/-- A fixed countable dense family of three-dimensional L² wave packets. -/
def packets : ℕ → X := TopologicalSpace.denseSeq X

/-- The coefficients and free frame determine membership in the full complex spectrum
through the Dyson series on a single fixed sequence. The second alternative includes
failure of dense range. Infinite quantifiers refer to exact continuum amplitudes. -/
lemma spectrum_of_background (a : Background) {P : ℝ} (hP : 0 < P) (ζ z : ℂ) :
    let D := a.periodMap hP ζ
    let r := fun n => probeResidual z (packets n) (D (packets n)) (D (D (packets n)))
    z ∈ spectrum ℂ (doubled D) ↔
      (∀ C : ℝ≥0, ∃ i j, (C : ℝ) * dist (r i) (r j) < dist (packets i) (packets j)) ∨
      (∃ j, ∃ ε > (0 : ℝ), ∀ i, ε ≤ dist (packets j) (r i)) :=
  spectrum_from_probes (a.periodMap hP ζ) packets (TopologicalSpace.denseRange_denseSeq X) z

end ColdAtoms.DipolarBogoliubovGenerator
