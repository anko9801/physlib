/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Fourier.Plancherel
import PhyslibAlpha.Mathematics.MeasureTheory.PhaseEvolution
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiScaling
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pair contact traces under Gross–Pitaevskii scaling

An integrable short-range kernel approaches a contact trace on a mixed Sobolev ball.

## i. Overview

In Fourier variables the total momentum is `k` and the individual momenta are `k-q,q`.
One derivative in each particle gives a weight equivalent to the product of the two
first-order Sobolev weights. Cauchy–Schwarz on the momentum fibers gives a bound uniform
in total momentum. The pair amplitude may vary with particle number, and a Banach-valued
amplitude retains spectator variables.

## ii. Key results

- `tendsto_scattering_average` gives convergence in position space to the pair diagonal.
- `tendsto_scattering_trace` replaces the finite-range scattering kernel by its contact mass.

## iii. Table of contents

- A. A uniform bound on the momentum fibers
- B. Convergence on mixed Sobolev balls
- C. Position-space interpretation

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, Ann. of Math. 172 (2010), 291–370.
-/

@[expose] public noncomputable section

namespace ColdAtoms.MicroscopicContact

open MeasureTheory Real Filter GrossPitaevskiiScaling
open scoped FourierTransform Topology

/-! ## A. A uniform bound on the momentum fibers -/

/-- Reciprocal first-order Sobolev weight for one particle momentum. -/
def weight (q : Position) : ℝ := (1 + ‖q‖)⁻¹

private lemma continuous_weight : Continuous weight := by
  unfold weight
  exact (continuous_const.add continuous_norm).inv₀ (fun q => (show 0 < 1 + ‖q‖ by positivity).ne')

private lemma weight_nonneg (q : Position) : 0 ≤ weight q := by unfold weight; positivity

private lemma weight_fourth : Integrable (fun q : Position => weight q ^ 4) := by
  have h := integrable_one_add_norm (E := Position) (μ := volume) (r := 4) (by norm_num)
  convert h using 1
  funext q
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖q‖)]
  norm_cast
  simp [weight, inv_pow]

private lemma cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf₀) (.of_forall hg₀) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using he

/-- Bound on the squared norm of the trace, independent of the total momentum. -/
def traceBound (m : Position → ℂ) : ℝ :=
  √(∫ q, (‖m q‖ ^ 2 * weight q ^ 2) ^ 2) * √(∫ q, weight q ^ 4)

/-- Multiplier on a fiber of fixed total momentum after removing both Sobolev weights. -/
def fiber (m : Position → ℂ) (k q : Position) : ℂ :=
  m q * (weight q * weight (k - q) : ℝ)

private lemma fiber_bound {m : Position → ℂ} (hm : Continuous m) {M : ℝ} (hb : ∀ q, ‖m q‖ ≤ M)
    (k : Position) : MemLp (fiber m k) 2 volume ∧
      (∫ q, ‖fiber m k q‖ ^ 2) ≤ traceBound m := by
  let a := fun q => ‖m q‖ ^ 2 * weight q ^ 2
  let b := fun q => weight (k - q) ^ 2
  have hfour : MemLp (fun q => weight q ^ 2) 2 volume := by
    apply (memLp_two_iff_integrable_sq (continuous_weight.pow 2).aestronglyMeasurable).2
    simpa only [Pi.pow_apply, ← pow_mul] using weight_fourth
  have ha : MemLp a 2 volume := by
    apply (hfour.const_mul (M ^ 2)).of_le ((hm.norm.pow 2).mul
      (continuous_weight.pow 2)).aestronglyMeasurable
    refine .of_forall fun q => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact hb q
  have hpres := volume.measurePreserving_sub_left k
  have hb' : MemLp b 2 volume := hfour.comp_measurePreserving hpres
  have he (q) : ‖fiber m k q‖ ^ 2 = a q * b q := by
    simp only [fiber, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, a, b]
    ring
  have hfb : Continuous (fiber m k) := hm.mul (Complex.continuous_ofReal.comp
    (continuous_weight.mul (continuous_weight.comp (continuous_const.sub continuous_id))))
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hfb.aestronglyMeasurable).2
    simp_rw [he]
    exact ha.integrable_mul hb'
  · simp_rw [he]
    apply (cs ha hb' (fun q => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ => sq_nonneg _)).trans_eq
    have hz : (∫ q, b q ^ 2) = ∫ q, weight q ^ 4 := by
      simpa [b, ← pow_mul] using integral_sub_left_eq_self (fun q => weight q ^ 4) volume k
    rw [hz]
    rfl

/-! ## B. Convergence on mixed Sobolev balls -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Fourier contact trace of a weighted pair amplitude in total and relative momentum
coordinates. The physical Fourier amplitude is `weight q * weight (k-q) * z(k,q)`. -/
def trace (m : Position → ℂ) (z : Position × Position → E) (k : Position) : E :=
  ∫ q, fiber m k q • z (k, q)

omit [NormedSpace ℂ E] in
private lemma slices {z : Position × Position → E} (hz : MemLp z 2 volume) :
    ∀ᵐ k, MemLp (fun q => z (k, q)) 2 volume := by
  filter_upwards [hz.aestronglyMeasurable.prodMk_left, hz.norm.integrable_sq.prod_right_ae]
    with k hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

/-- The squared L² norm of the trace is bounded by the mixed first-order energy
times a constant determined by the multiplier. -/
lemma trace_estimate {m : Position → ℂ} (hm : Continuous m) {M : ℝ} (hb : ∀ q, ‖m q‖ ≤ M)
    {z : Position × Position → E} (hz : MemLp z 2 volume) :
    MemLp (trace m z) 2 volume ∧
      (∫ k, ‖trace m z k‖ ^ 2) ≤ traceBound m * ∫ p, ‖z p‖ ^ 2 := by
  have hmz : AEStronglyMeasurable (trace m z) volume := by
    have hc : Continuous (fun p : Position × Position => fiber m p.1 p.2) :=
      (hm.comp continuous_snd).mul (Complex.continuous_ofReal.comp
        ((continuous_weight.comp continuous_snd).mul
          (continuous_weight.comp (continuous_fst.sub continuous_snd))))
    exact (hc.aestronglyMeasurable.smul hz.aestronglyMeasurable).integral_prod_right'
  have hle : ∀ᵐ k, ‖trace m z k‖ ^ 2 ≤ traceBound m * ∫ q, ‖z (k, q)‖ ^ 2 := by
    filter_upwards [slices hz] with k hk
    obtain ⟨hf, hf'⟩ := fiber_bound hm hb k
    have hcs := cs hf.norm hk.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h := norm_integral_le_integral_norm (μ := volume) (fun q => fiber m k q • z (k,q))
    simp only [norm_smul] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) (h.trans hcs) 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hf' (integral_nonneg fun _ => sq_nonneg _))
  have hmaj := hz.norm.integrable_sq.integral_prod_left.const_mul (traceBound m)
  have hi := hmaj.mono' (hmz.norm.pow 2) (hle.mono fun k hk => by
    simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hk)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmz).2 hi, (integral_mono_ae hi hmaj hle).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hz.norm.integrable_sq]
  rfl

private lemma tendsto_traceBound {m : ℕ → Position → ℂ} (hm : ∀ n, Continuous (m n))
    {M : ℝ} (hb : ∀ n q, ‖m n q‖ ≤ M) (hl : ∀ q, Tendsto (fun n => m n q) atTop (𝓝 0)) :
    Tendsto (fun n => traceBound (m n)) atTop (𝓝 0) := by
  let g := fun n q => (‖m n q‖ ^ 2 * weight q ^ 2) ^ 2
  have ht : Tendsto (fun n => ∫ q, g n q) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Position, (0 : ℝ) by simp]
    apply tendsto_integral_filter_of_dominated_convergence (fun q => M ^ 4 * weight q ^ 4)
    · exact .of_forall fun n => (((hm n).norm.pow 2).mul
        (continuous_weight.pow 2) |>.pow 2).aestronglyMeasurable
    · refine .of_forall fun n => .of_forall fun q => ?_
      change ‖(_ ^ 2 : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb n q) 4)
        (pow_nonneg (weight_nonneg q) _)
    · exact weight_fourth.const_mul _
    · exact .of_forall fun q => by
        simpa [g] using ((((hl q).norm.pow 2).mul_const (weight q ^ 2)).pow 2)
  simpa only [Function.comp_apply, traceBound, g, sqrt_zero, zero_mul] using
    (continuous_sqrt.continuousAt.tendsto.comp ht).mul_const (√(∫ q, weight q ^ 4))

/-- Both one-particle first-order weights in the original independent momenta. -/
def mixedAmplitude (ψ : Position × Position → E) (p : Position × Position) : E :=
  (((1 + ‖p.1‖) * (1 + ‖p.2‖) : ℝ) : ℂ) • ψ p

/-- At total momentum `k`, integrate the two-particle Fourier amplitude over `q`
against the Fourier multiplier of the spatial pair kernel. -/
def collapse (m : Position → ℂ) (ψ : Position × Position → E) (k : Position) : E :=
  ∫ q, m q • ψ (k - q, q)

private def shear : Position × Position ≃ᵐ Position × Position where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma shear_preserving : MeasurePreserving shear volume volume :=
  measurePreserving_sub_prod volume volume

private lemma fiber_mixed (m : Position → ℂ) (ψ : Position × Position → E) (k q : Position) :
    fiber m k q • mixedAmplitude ψ (shear (k, q)) = m q • ψ (k - q, q) := by
  change (m q * ↑(weight q * weight (k - q))) •
    ((((1 + ‖k - q‖) * (1 + ‖q‖) : ℝ) : ℂ) • ψ (k - q, q)) = _
  rw [smul_smul]
  unfold weight
  congr 1
  push_cast
  field_simp [show (1 : ℂ) + ↑‖q‖ ≠ 0 by exact_mod_cast (by positivity : (1 : ℝ) + ‖q‖ ≠ 0),
    show (1 : ℂ) + ↑‖k - q‖ ≠ 0 by exact_mod_cast (by positivity : (1 : ℝ) + ‖k - q‖ ≠ 0)]

private lemma collapse_sub {m : Position → ℂ} (hm : Continuous m) {M : ℝ}
    (hb : ∀ q, ‖m q‖ ≤ M) (c : ℂ) {ψ : Position × Position → E}
    (hz : MemLp (mixedAmplitude ψ) 2 volume) :
    (fun k => collapse m ψ k - collapse (fun _ => c) ψ k) =ᵐ[volume]
      trace (fun q => m q - c) (mixedAmplitude ψ ∘ shear) := by
  filter_upwards [slices (hz.comp_measurePreserving shear_preserving)] with k hk
  have hi {b : Position → ℂ} (hc : Continuous b) {B : ℝ} (hB : ∀ q, ‖b q‖ ≤ B) :
      Integrable (fun q => b q • ψ (k - q, q)) := by
    simp_rw [← fiber_mixed b ψ]
    exact memLp_one_iff_integrable.mp ((fiber_bound hc hB k).1.smul hk)
  unfold collapse trace
  rw [← integral_sub (hi hm hb) (hi continuous_const (fun _ => le_refl ‖c‖))]
  congr 1
  funext q
  simp only [Function.comp_apply, fiber_mixed, sub_smul]

/-- Uniform replacement of a shrinking pair kernel by contact evaluation. The input
may vary with particle number under a common mixed Sobolev energy bound. -/
lemma tendsto_collapse {m : Position → ℂ} (hm : Continuous m) {M : ℝ} (hb : ∀ q, ‖m q‖ ≤ M)
    {ψ : ℕ → Position × Position → E} (hz : ∀ n, MemLp (mixedAmplitude (ψ n)) 2 volume)
    {C : ℝ} (hC : ∀ n, (∫ p, ‖mixedAmplitude (ψ n) p‖ ^ 2) ≤ C) :
    Tendsto (fun n : ℕ => ∫ k, ‖collapse (fun q => m (((n : ℝ) + 1)⁻¹ • q)) (ψ n) k -
      collapse (fun _ => m 0) (ψ n) k‖ ^ 2) atTop (𝓝 0) := by
  let b := fun (n : ℕ) (q : Position) => m (((n : ℝ) + 1)⁻¹ • q)
  let d := fun n q => b n q - m 0
  have hc (n) : Continuous (b n) := by dsimp [b]; fun_prop
  have hdc (n) : Continuous (d n) := (hc n).sub continuous_const
  have hd (n q) : ‖d n q‖ ≤ M + ‖m 0‖ := (norm_sub_le _ _).trans (add_le_add (hb _) le_rfl)
  have hlim (q : Position) : Tendsto (fun n => d n q) atTop (𝓝 0) := by
    have hn := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • q) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hn).smul_const q
    simpa [d, b] using ((hm.tendsto 0).comp hs).sub_const (m 0)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun n => traceBound (d n) * C) _ (by
      simpa using (tendsto_traceBound hdc hd hlim).mul_const C)
  intro n
  let z := mixedAmplitude (ψ n) ∘ shear
  have h := (trace_estimate (hdc n) (hd n) ((hz n).comp_measurePreserving shear_preserving)).2
  have he := collapse_sub (hc n) (fun q => hb _) (m 0) (hz n)
  calc
    _ = ∫ k, ‖trace (d n) z k‖ ^ 2 := integral_congr_ae (he.mono fun _ h => congrArg (‖·‖ ^ 2) h)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (by
      simp only [Function.comp_apply]
      rw [shear_preserving.integral_comp' (fun p => ‖mixedAmplitude (ψ n) p‖ ^ 2)]
      exact hC n) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

/-- The contact multiplier is the scattering coupling `8πa` for arbitrary uniformly
mixed-Sobolev-bounded sequences of two-particle amplitudes. -/
lemma tendsto_scattering_trace {V u : ℝ → ℝ} {R a : ℝ} (h : RadialSolution V u R a)
    {ψ : ℕ → Position × Position → E} (hz : ∀ n, MemLp (mixedAmplitude (ψ n)) 2 volume)
    {C : ℝ} (hC : ∀ n, (∫ p, ‖mixedAmplitude (ψ n) p‖ ^ 2) ≤ C) :
    let W : Position → ℂ := fun x => (radialKernel V u R x : ℝ)
    Tendsto (fun n : ℕ => ∫ k, ‖collapse (fun q => 𝓕 W (((n : ℝ) + 1)⁻¹ • q)) (ψ n) k -
      collapse (fun _ => (↑(8 * π * a) : ℂ)) (ψ n) k‖ ^ 2) atTop (𝓝 0) := by
  intro W
  have hi : Integrable W := (integrable_radialKernel h).ofReal
  have hc : Continuous (𝓕 W) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have he : 𝓕 W 0 = (↑(8 * π * a) : ℂ) := by
    calc
      _ = ∫ x, (↑(radialKernel V u R x) : ℂ) := by simp [Real.fourier_eq, W]
      _ = _ := integral_ofReal.trans (congrArg Complex.ofReal (integral_radialKernel h))
  rw [← he]
  exact tendsto_collapse hc (Real.norm_fourier_le_integral_norm W) hz hC

/-! ## C. Position-space interpretation -/

/-- Inverse Fourier reconstruction of a pair wave at two independent positions. -/
def pairWave (ψ : Position × Position → E) (x y : Position) : E :=
  ∫ p, (𝐞 (inner ℝ p.1 x + inner ℝ p.2 y) : ℂ) • ψ p

/-- For integrable Fourier data the single inverse transform of the collapsed wave
reconstructs both particles at the same position, with the prescribed multiplier. -/
lemma fourierInv_collapse {ψ : Position × Position → E} (hψ : Integrable ψ)
    {m : Position → ℂ} (hm : Continuous m) {M : ℝ} (hb : ∀ q, ‖m q‖ ≤ M) (x : Position) :
    𝓕⁻ (collapse m ψ) x = pairWave (fun p => m p.2 • ψ p) x x := by
  let g (p : Position × Position) :=
    (𝐞 (inner ℝ p.1 x + inner ℝ p.2 x) : ℂ) • (m p.2 • ψ p)
  have hg : Integrable g := by
    refine (hψ.norm.const_mul M).mono' ?_ (.of_forall fun p => ?_)
    · have hc : Continuous fun p : Position × Position =>
          (𝐞 (inner ℝ p.1 x + inner ℝ p.2 x) : ℂ) := by
        apply continuous_subtype_val.comp (Real.continuous_fourierChar.comp _)
        fun_prop
      exact hc.aestronglyMeasurable.smul
        ((hm.comp continuous_snd).aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    · simpa only [g, norm_smul, Circle.norm_coe, one_mul] using
        mul_le_mul_of_nonneg_right (hb p.2) (norm_nonneg (ψ p))
  change _ = ∫ p, g p
  rw [← shear_preserving.integral_comp' g, Real.fourierInv_eq]
  have hi : Integrable (fun p => g (shear p)) := shear_preserving.integrable_comp_of_integrable hg
  rw [Measure.volume_eq_prod, integral_prod (fun p => g (shear p)) hi]
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [collapse, Circle.smul_def, ← integral_smul]
    congr 1
    funext q
    change _ = (𝐞 (inner ℝ (k - q) x + inner ℝ q x) : ℂ) • (m q • ψ (k - q, q))
    rw [inner_sub_left, sub_add_cancel]

variable [CompleteSpace E]

/-- The Fourier multiplier of a finite-range kernel acts by averaging the pair wave
with its second particle displaced by a scaled separation. -/
lemma fourierInv_scattering_average {ψ : Position × Position → E} (hψ : Integrable ψ)
    {W : Position → ℂ} (hW : Integrable W) (h : ℝ) (x : Position) :
    𝓕⁻ (collapse (fun q => 𝓕 W (h • q)) ψ) x =
      ∫ z, W z • pairWave ψ x (x - h • z) := by
  have hc : Continuous (𝓕 W) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hW
  have hb (q : Position) := Real.norm_fourier_le_integral_norm W (h • q)
  have hc' : Continuous (fun q : Position => 𝓕 W (h • q)) :=
    hc.comp (by fun_prop : Continuous (fun q : Position => h • q))
  rw [fourierInv_collapse hψ hc' hb]
  let g (p : (Position × Position) × Position) :=
    (𝐞 (inner ℝ p.1.1 x + inner ℝ p.1.2 (x - h • p.2)) : ℂ) • (W p.2 • ψ p.1)
  have hi : Integrable g := by
    have H := hψ.norm.mul_prod hW.norm
    refine H.mono' ?_ (.of_forall fun p => ?_)
    · have hc' : Continuous (fun p : (Position × Position) × Position =>
          (𝐞 (inner ℝ p.1.1 x + inner ℝ p.1.2 (x - h • p.2)) : ℂ)) := by
        apply continuous_subtype_val.comp (Real.continuous_fourierChar.comp _)
        fun_prop
      exact hc'.aestronglyMeasurable.smul
        (hW.aestronglyMeasurable.comp_snd.smul hψ.aestronglyMeasurable.comp_fst)
    · simp only [g, norm_smul, Circle.norm_coe, one_mul, mul_comm (‖W _‖)]
      exact le_rfl
  unfold pairWave
  calc
    _ = ∫ p, ∫ z, g (p, z) := by
      apply integral_congr_ae
      refine .of_forall fun p => ?_
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
      rw [← integral_smul_const, ← integral_smul]
      congr 1
      funext z
      have phase : inner ℝ p.1 x + inner ℝ p.2 (x - h • z) =
          (inner ℝ p.1 x + inner ℝ p.2 x) + -inner ℝ z (h • p.2) := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm z p.2]
        ring
      change _ = (𝐞 (inner ℝ p.1 x + inner ℝ p.2 (x - h • z)) : ℂ) • (W z • ψ p)
      rw [phase]
      simp only [AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul, mul_assoc]
    _ = ∫ z, ∫ p, g (p, z) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        simp only [← integral_smul, g, smul_comm (W z)]

private lemma integrable_collapse {ψ : Position × Position → ℂ} (hψ : Integrable ψ)
    {m : Position → ℂ} (hm : Continuous m) {M : ℝ} (hb : ∀ q, ‖m q‖ ≤ M) :
    Integrable (collapse m ψ) := by
  let g := fun p : Position × Position => m p.2 • ψ p
  have hg : Integrable g := (hψ.norm.const_mul M).mono'
    ((hm.comp continuous_snd).aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    (.of_forall fun p => by
      simpa only [g, norm_smul] using mul_le_mul_of_nonneg_right (hb p.2) (norm_nonneg (ψ p)))
  exact (shear_preserving.integrable_comp_of_integrable hg).integral_prod_left

private lemma inverse_difference {u v : Position → ℂ} (hu : Integrable u) (hv : Integrable v)
    (h₂ : MemLp (u - v) 2 volume) :
    (∫ x, ‖𝓕⁻ u x - 𝓕⁻ v x‖ ^ 2) = ∫ k, ‖u k - v k‖ ^ 2 := by
  let f := h₂.toLp (u - v)
  let b := (Lp.fourierTransformₗᵢ Position ℂ).symm f
  have he : ⇑(𝓕 b : Lp ℂ 2 (volume : Measure Position)) =ᵐ[volume] (u - v) := by
    change ⇑((Lp.fourierTransformₗᵢ Position ℂ) ((Lp.fourierTransformₗᵢ Position ℂ).symm f)) =ᵐ[_] _
    simpa using h₂.coeFn_toLp
  have hm := FourierPlancherel.inverse_rep (hu.sub hv) he
  have split (x : Position) : 𝓕⁻ (u - v) x = 𝓕⁻ u x - 𝓕⁻ v x := by
    simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff (-x)).mpr hu)
      ((Real.fourierIntegral_convergent_iff (-x)).mpr hv)
  calc
    _ = ∫ x, ‖b x‖ ^ 2 := integral_congr_ae (hm.mono fun x hx =>
      congrArg (‖·‖ ^ 2) ((split x).symm.trans hx.symm))
    _ = ‖f‖ ^ 2 := by rw [← L2.norm_sq_eq_integral b, LinearIsometryEquiv.norm_map]
    _ = _ := by
      rw [L2.norm_sq_eq_integral f]
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun _ h => congrArg (‖·‖ ^ 2) h)

/-- Position-space contact limit for reconstructed waves. Both the finite-range
average and the diagonal are evaluated at actual particle positions. -/
lemma tendsto_scattering_average {V u : ℝ → ℝ} {R a : ℝ} (hs : RadialSolution V u R a)
    {ψ : ℕ → Position × Position → ℂ} (hi : ∀ n, Integrable (ψ n))
    (hz : ∀ n, MemLp (mixedAmplitude (ψ n)) 2 volume)
    {C : ℝ} (hC : ∀ n, (∫ p, ‖mixedAmplitude (ψ n) p‖ ^ 2) ≤ C) :
    let W : Position → ℂ := fun z => (radialKernel V u R z : ℝ)
    Tendsto (fun n : ℕ => ∫ x, ‖(∫ z, W z • pairWave (ψ n) x (x - ((n : ℝ) + 1)⁻¹ • z)) -
      (↑(8 * π * a) : ℂ) • pairWave (ψ n) x x‖ ^ 2) atTop (𝓝 0) := by
  intro W
  have hW : Integrable W := (integrable_radialKernel hs).ofReal
  have hc : Continuous (𝓕 W) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hW
  apply (tendsto_scattering_trace hs hz hC).congr
  intro n
  let m := fun q : Position => 𝓕 W (((n : ℝ) + 1)⁻¹ • q)
  let c : ℂ := ↑(8 * π * a)
  have hmc : Continuous m := hc.comp (by fun_prop : Continuous (fun q : Position =>
    ((n : ℝ) + 1)⁻¹ • q))
  have hmb (q) : ‖m q‖ ≤ ∫ z, ‖W z‖ := Real.norm_fourier_le_integral_norm W _
  have hD (q) : ‖m q - c‖ ≤ (∫ z, ‖W z‖) + ‖c‖ := (norm_sub_le ..).trans (by gcongr; exact hmb q)
  have h₂ := (trace_estimate (hmc.sub continuous_const) hD
    ((hz n).comp_measurePreserving shear_preserving)).1
  have he := inverse_difference (integrable_collapse (hi n) hmc hmb)
    (integrable_collapse (hi n) continuous_const (fun _ => le_refl ‖c‖))
    ((memLp_congr_ae (collapse_sub hmc hmb c (hz n))).mpr h₂)
  rw [← he]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only [m]
  rw [fourierInv_scattering_average (hi n) hW, fourierInv_collapse (hi n) continuous_const
    (fun _ => le_refl ‖c‖)]
  change ‖_ - pairWave (fun p => c • ψ n p) x x‖ ^ 2 = ‖_ - c • pairWave (ψ n) x x‖ ^ 2
  simp only [pairWave, ← integral_smul, smul_comm c]

end ColdAtoms.MicroscopicContact
