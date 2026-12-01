/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarContinuumFloquet
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Module
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Resolvent test for a continuum Bogoliubov return

A real quadratic pencil tests the entire spectrum of the doubled period map.

## i. Overview

The Hilbert space contains all three square-integrable spin amplitudes on continuous momentum space.
The cubic GP variation is real-linear. Complexification doubles the perturbation
space. Testing invertibility keeps track of continuous spectrum and failure of surjectivity.
Dense strong initial data and a uniform bound on their real span give a unique bounded
extension. Two applications to a dense sequence then determine its full spectrum.

## ii. Key results

- `mem_spectrum_iff` characterizes the full complex spectrum by a single real pencil.
- `neutral_spectrum` transfers the neutral differential mode to the operator spectrum.
- `existsUnique_return` extends dense strong records to the full amplitude space.
- `spectrum_from_probes` tests the whole spectrum with one- and two-period data.

## iii. Table of contents

- A. Complexification of physical perturbations
- B. Quadratic resolvent
- C. The continuum differential return
- D. Reconstruction from strong return data

## iv. References

- Y. Kawaguchi and M. Ueda, *Spinor Bose–Einstein condensates*. https://arxiv.org/abs/1001.2072
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFloquetResolvent

open DipolarEuclidean DipolarKineticHeating DipolarContinuumFloquet MeasureTheory
open scoped ComplexConjugate Topology FourierTransform NNReal

/-- Square-integrable perturbations in three-dimensional continuum momentum space. -/
abbrev X := Spin → (Wave →₂[(volume : Measure Wave)] ℂ)

/-- Doubled particle and hole amplitudes. -/
abbrev Doubled := X × X

/-! ## A. Complexification of physical perturbations -/

/-- Pointwise conjugation of the Fourier amplitudes, viewed over the reals. -/
def conjugation : X →L[ℝ] X :=
  ContinuousLinearMap.pi fun i => (Complex.conjCLE.toContinuousLinearMap.compLpL 2
    volume).comp (ContinuousLinearMap.proj i)

private lemma conj_ae (u : X) (i : Spin) :
    ⇑(conjugation u i) =ᵐ[volume] fun k => conj (u i k) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (u i)

private lemma conj_conj (u : X) : conjugation (conjugation u) = u := by
  funext i; apply Lp.ext
  filter_upwards [conj_ae (conjugation u) i, conj_ae u i] with k h h'
  simp [h, h']

private lemma conj_smul (z : ℂ) (u : X) : conjugation (z • u) = conj z • conjugation u := by
  funext i; apply Lp.ext
  filter_upwards [conj_ae (z • u) i, conj_ae u i, Lp.coeFn_smul z (u i),
    Lp.coeFn_smul (conj z) (conjugation u i)] with k a b c d
  change _ = (conj z • conjugation u i) k
  rw [a, d]
  change conj ((z • u i) k) = conj z * (conjugation u i k)
  rw [c, Pi.smul_apply, smul_eq_mul, map_mul, b]

/-- Encode real and imaginary physical perturbations as a particle–hole pair. -/
def pack (v : X × X) : Doubled :=
  (v.1 + Complex.I • v.2, conjugation (v.1 - Complex.I • v.2))

/-- Recover the two physical perturbations from a particle–hole pair. -/
def unpack (v : Doubled) : X × X :=
  (((1 / 2 : ℂ) • (v.1 + conjugation v.2)), ((-Complex.I / 2) • (v.1 - conjugation v.2)))

private lemma unpack_pack (v : X × X) : unpack (pack v) = v := by
  rcases v with ⟨v, w⟩
  simp only [unpack, pack, conj_conj, Prod.mk.injEq]
  constructor <;> match_scalars <;> ring_nf; norm_num [Complex.I_sq]

private lemma pack_unpack (v : Doubled) : pack (unpack v) = v := by
  rcases v with ⟨v, w⟩
  simp only [pack, unpack, Prod.mk.injEq]
  constructor
  · match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  · apply_fun conjugation using (Function.LeftInverse.injective conj_conj)
    rw [conj_conj]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

private lemma pack_bijective : Function.Bijective pack :=
  ⟨(Function.LeftInverse.injective unpack_pack), (Function.RightInverse.surjective pack_unpack)⟩

private lemma pack_add (v w : X × X) : pack (v + w) = pack v + pack w := by
  ext1 <;> simp [pack, smul_add, map_sub, map_add] <;> abel

/-- Multiplication by a complex spectral parameter in real physical coordinates. -/
def rotatePair (z : ℂ) (v : X × X) : X × X :=
  (z.re • v.1 - z.im • v.2, z.im • v.1 + z.re • v.2)

private lemma pack_rotate (z : ℂ) (v : X × X) : pack (rotatePair z v) = z • pack v := by
  ext1
  · simp only [pack, rotatePair, Prod.smul_fst]
    change (z.re • v.1 - z.im • v.2) + Complex.I • (z.im • v.1 + z.re • v.2) =
      z • (v.1 + Complex.I • v.2)
    match_scalars <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · change conjugation _ = z • conjugation _
    rw [← Complex.conj_conj z, ← conj_smul]
    congr 1
    simp only [rotatePair, Complex.conj_conj]
    match_scalars <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

lemma pack_cont : Continuous pack := by unfold pack; fun_prop

lemma unpack_cont : Continuous unpack := by unfold unpack; fun_prop

/-- The particle–hole encoding as a real Banach-space equivalence. -/
def packEquiv : (X × X) ≃L[ℝ] Doubled where
  toFun := pack
  invFun := unpack
  left_inv := by exact unpack_pack
  right_inv := by exact pack_unpack
  map_add' := by exact pack_add
  map_smul' r v := by
    change pack (r • v.1, r • v.2) = r • pack v
    ext1 <;> simp [pack, smul_add, smul_sub, smul_comm Complex.I r]
  continuous_toFun := pack_cont
  continuous_invFun := unpack_cont

/-- Canonical complex Bogoliubov operator of a bounded real-linear return. -/
def doubled (D : X →L[ℝ] X) : Doubled →L[ℂ] Doubled where
  toFun v := pack (D (unpack v).1, D (unpack v).2)
  map_add' u v := by
    obtain ⟨a, rfl⟩ := pack_bijective.2 u
    obtain ⟨b, rfl⟩ := pack_bijective.2 v
    rw [← pack_add, unpack_pack, unpack_pack, unpack_pack, ← pack_add]
    simp
  map_smul' z v := by
    obtain ⟨a, rfl⟩ := pack_bijective.2 v
    simp only [← pack_rotate, unpack_pack, RingHom.id_apply]
    congr 1; simp [rotatePair]
  cont := pack_cont.comp ((D.continuous.comp (continuous_fst.comp unpack_cont)).prodMk
    (D.continuous.comp (continuous_snd.comp unpack_cont)))

lemma doubled_pack (D : X →L[ℝ] X) (v : X × X) :
    doubled D (pack v) = pack (D v.1, D v.2) := by simp [doubled, unpack_pack]

/-! ## B. Quadratic resolvent -/

/-- Real pencil for a complex Floquet multiplier. -/
def pencil (D : X →L[ℝ] X) (z : ℂ) : X →L[ℝ] X :=
  (z.re • 1 - D) ^ 2 + (z.im ^ 2) • 1

private def block (D : X →L[ℝ] X) (z : ℂ) (v : X × X) : X × X :=
  rotatePair z v - (D v.1, D v.2)

private def flip (v : X × X) : X × X := (v.1, -v.2)

private lemma block_conj (D : X →L[ℝ] X) (z : ℂ) :
    block D (conj z) = flip ∘ block D z ∘ flip := by
  funext v
  ext1 <;> simp [flip, block, rotatePair, sub_eq_add_neg, smul_neg, neg_smul]; abel

private lemma block_product (D : X →L[ℝ] X) (z : ℂ) (v : X × X) :
    block D (conj z) (block D z v) = (pencil D z v.1, pencil D z v.2) := by
  ext1 <;> simp [block, rotatePair, pencil, pow_two,
    map_add, map_sub, map_smul] <;> module

private lemma pack_sub (v w : X × X) : pack (v - w) = pack v - pack w := by
  apply eq_sub_iff_add_eq.mpr
  rw [← pack_add, sub_add_cancel]

private lemma shift (D : X →L[ℝ] X) (z : ℂ) (v : X × X) :
    ((algebraMap ℂ (Doubled →L[ℂ] Doubled) z - doubled D) (pack v)) = pack (block D z v) := by
  change z • pack v - doubled D (pack v) = _
  rw [doubled_pack, ← pack_rotate, ← pack_sub]; rfl

private lemma transfer_bijective (D : X →L[ℝ] X) (z : ℂ) :
    Function.Bijective ⇑(algebraMap ℂ (Doubled →L[ℂ] Doubled) z - doubled D) ↔
      Function.Bijective (block D z) := by
  let F := ⇑(algebraMap ℂ (Doubled →L[ℂ] Doubled) z - doubled D)
  have he : F ∘ pack = pack ∘ block D z := funext (shift D z)
  change Function.Bijective F ↔ _
  constructor
  · intro h
    have hc := h.comp pack_bijective
    rw [he] at hc
    exact ⟨hc.1.of_comp, fun v => by
      obtain ⟨w, hw⟩ := hc.2 (pack v)
      exact ⟨w, pack_bijective.1 hw⟩⟩
  · intro h
    have hc := pack_bijective.comp h
    rw [← he] at hc
    exact ⟨fun x y hxy => by
      obtain ⟨a, rfl⟩ := pack_bijective.2 x
      obtain ⟨b, rfl⟩ := pack_bijective.2 y
      exact congrArg pack (hc.1 hxy), hc.2.of_comp⟩

private lemma block_bijective_iff (D : X →L[ℝ] X) (z : ℂ) :
    Function.Bijective (block D z) ↔ Function.Bijective (pencil D z) := by
  have hf : Function.Bijective flip := Function.Involutive.bijective (f := flip)
    (fun v => by simp [flip])
  have he (v : X × X) : block D z (block D (conj z) v) = (pencil D z v.1, pencil D z v.2) := by
    simpa [pencil] using block_product D (conj z) v
  constructor
  · intro h
    have hc : Function.Bijective (block D (conj z)) := by
      rw [block_conj]; exact hf.comp (h.comp hf)
    have hp := hc.comp h
    have heq : block D (conj z) ∘ block D z = Prod.map (pencil D z) (pencil D z) :=
      funext (block_product D z)
    rw [heq] at hp
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · exact congrArg Prod.fst (hp.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext hxy rfl))
    · obtain ⟨v, hv⟩ := hp.2 (x, 0)
      exact ⟨v.1, congrArg Prod.fst hv⟩
  · intro h
    refine ⟨fun v w hv => ?_, fun v => ?_⟩
    · have hh := congrArg (block D (conj z)) hv
      simp only [block_product, Prod.mk.injEq] at hh
      exact Prod.ext (h.1 hh.1) (h.1 hh.2)
    · obtain ⟨x, hx⟩ := h.2 v.1
      obtain ⟨y, hy⟩ := h.2 v.2
      exact ⟨block D (conj z) (x, y), (he _).trans (Prod.ext hx hy)⟩

/-- All spectral values of a bounded real-linear return on the continuum, including
non-eigenvalues. The Banach inverse theorem detects lack of surjectivity as well as kernel. -/
lemma mem_spectrum_iff (D : X →L[ℝ] X) (z : ℂ) :
    z ∈ spectrum ℂ (doubled D) ↔ ¬ IsUnit (pencil D z) := by
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective, transfer_bijective,
    block_bijective_iff, ContinuousLinearMap.isUnit_iff_bijective]

/-- The full Bogoliubov spectrum is invariant under complex conjugation. -/
lemma conjugate_spectrum (D : X →L[ℝ] X) (z : ℂ) :
    conj z ∈ spectrum ℂ (doubled D) ↔ z ∈ spectrum ℂ (doubled D) := by
  simp [mem_spectrum_iff, pencil]

/-! ## C. The continuum differential return -/

/-- An ordinary Hilbert-space amplitude and a kinetic-energy amplitude represent the
same perturbation at nonzero momenta. -/
def Represents (a : X) (v : Spin → Profile) : Prop :=
  ∀ i, ⇑(a i) =ᵐ[kineticMeasure] ⇑(v i)

private lemma lift_ae {p : Wave → Prop} (h : ∀ᵐ k ∂volume, p k) : ∀ᵐ k ∂kineticMeasure, p k :=
  (withDensity_absolutelyContinuous _ _).ae_le h

/-- A strong BdG perturbation also lies in ordinary momentum-space L². Integrability
in position controls low frequencies and finite kinetic energy controls the tail. -/
lemma exists_amplitude {d ψ η v t} (h : IsBdGAt d ψ η v t) : ∃ a : X, Represents a (v t) := by
  have component (i : Spin) : MemLp (𝓕 (fun x => η t x i)) 2 volume := by
    let f := fun x => η t x i
    have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (h.profile_integrable i)
    have hw := MemLp.ae_eq (h.represents i) (Lp.memLp (v t i))
    have he := (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable (μ := kineticMeasure))).mp hw
    have hm : Measurable dispersion := by unfold dispersion; fun_prop
    have hg := (integrable_withDensity_iff_integrable_smul hm).mp he
    let B := Metric.closedBall (0 : Wave) 1
    have hB := isCompact_closedBall (0 : Wave) 1
    let M := ∫ x, ‖f x‖
    have hlo : Integrable (B.indicator (fun _ => M ^ 2)) volume := by
      exact (integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    apply (hlo.add hg).mono' (hc.norm.pow 2).aestronglyMeasurable
    filter_upwards with k
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    change ‖𝓕 f k‖ ^ 2 ≤ B.indicator _ k + (dispersion k : ℝ) * ‖𝓕 f k‖ ^ 2
    by_cases hk : k ∈ B
    · rw [Set.indicator_of_mem hk]
      exact (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm f k) 2).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_notMem hk, zero_add]
      have hk' : 1 < ‖k‖ := lt_of_not_ge (fun e => hk (mem_closedBall_zero_iff.mpr e))
      apply le_mul_of_one_le_left (sq_nonneg _)
      rw [dispersion, Real.coe_toNNReal _ (by positivity)]
      calc
        1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (‖k‖ - 1)])
  refine ⟨fun i => (component i).toLp _, fun i => ?_⟩
  filter_upwards [lift_ae (component i).coeFn_toLp, h.represents i] with k ha hv
  exact ha.trans hv.symm

private lemma represents_smul {a : X} {v} (h : Represents a v) (r : ℂ) :
    Represents (r • a) (r • v) := by
  intro i
  filter_upwards [lift_ae (Lp.coeFn_smul r (a i)), Lp.coeFn_smul r (v i), h i] with k ha hv he
  change (r • a i) k = (r • v i) k
  rw [ha, hv]; simp [he]

private lemma represents_sub {a b : X} {u v} (ha : Represents a u) (hb : Represents b v) :
    Represents (a - b) (u - v) := by
  intro i
  filter_upwards [lift_ae (Lp.coeFn_sub (a i) (b i)), Lp.coeFn_sub (u i) (v i), ha i, hb i]
    with k h h' ea eb
  change (a i - b i) k = (u i - v i) k
  rw [h, h']; simp [ea, eb]

private lemma represents_add {a b : X} {u v} (ha : Represents a u) (hb : Represents b v) :
    Represents (a + b) (u + v) := by
  intro i
  filter_upwards [lift_ae (Lp.coeFn_add (a i) (b i)), Lp.coeFn_add (u i) (v i), ha i, hb i]
    with k h h' ea eb
  change (a i + b i) k = (u i + v i) k
  rw [h, h']; simp [ea, eb]

private lemma represents_real {a : X} {v} (h : Represents a v) (r : ℝ) :
    Represents (r • a) (r • v) := by simpa only [Complex.coe_smul] using! represents_smul h (r : ℂ)

private lemma of_zero {v} (h : Represents 0 v) : v = 0 := by
  funext i; apply Lp.ext
  filter_upwards [lift_ae (Lp.coeFn_zero ℂ 2 (volume : Measure Wave)),
    Lp.coeFn_zero ℂ 2 kineticMeasure, h i] with k h₁ h₂ he
  exact he.symm.trans (h₁.trans h₂.symm)

/-- Initial and phase-corrected final data of strong continuum BdG perturbations. -/
def strongReturns (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ : ℂ) : Set (X × X) :=
  {p | ∃ (η : ℝ → Field) (v : ℝ → Spin → Profile),
    (∀ t ∈ Set.Icc 0 P, IsBdGAt d ψ η v t) ∧ Represents p.1 (v 0) ∧
      Represents p.2 (conj ζ • v P)}

/-- Closure in ordinary square-integrable amplitude of the strong one-period records. -/
def returnGraph (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ : ℂ) : Set (X × X) :=
  closure (strongReturns d ψ P ζ)

/-- Well-posed bounded continuation of the strong differential return on the amplitude space. -/
def IsReturn (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ : ℂ) (D : X →L[ℝ] X) : Prop :=
  ∀ x y, (x, y) ∈ returnGraph d ψ P ζ ↔ y = D x

/-- Unique solvability for every imposed particle–hole boundary jump. This only uses
the GP variational equation through the square-integrable closure of its strong trajectories. -/
def SolvesBoundary (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ z : ℂ) : Prop :=
  ∀ f : X × X, ∃! v : X × X,
    (v.1, (rotatePair z v).1 - f.1) ∈ returnGraph d ψ P ζ ∧
    (v.2, (rotatePair z v).2 - f.2) ∈ returnGraph d ψ P ζ

/-- Full spectral membership is equivalent to failure of the twisted continuum boundary
problem for some source. It also detects non-eigenvalues of the return. -/
lemma spectrum_iff_boundary {d ψ P ζ D} (h : IsReturn d ψ P ζ D) (z : ℂ) :
    z ∈ spectrum ℂ (doubled D) ↔ ¬ SolvesBoundary d ψ P ζ z := by
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective, transfer_bijective]
  apply not_congr
  have he (v f : X × X) : (v.1, (rotatePair z v).1 - f.1) ∈ returnGraph d ψ P ζ ∧
      (v.2, (rotatePair z v).2 - f.2) ∈ returnGraph d ψ P ζ ↔ block D z v = f := by
    rw [h, h]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Prod.ext (by change _ - _ = _; rw [← h₁, sub_sub_cancel])
        (by change _ - _ = _; rw [← h₂, sub_sub_cancel])
    · intro hv
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hv
      change (rotatePair z v).1 - D v.1 = f.1 at h₁
      change (rotatePair z v).2 - D v.2 = f.2 at h₂
      simp [← h₁, ← h₂]
  simp only [SolvesBoundary, he]
  exact Function.bijective_iff_existsUnique _

/-- A strong doubled mode fixes the action of the bounded return on both initial amplitudes. -/
lemma rotatePair_eq_of_mode {d ψ P ζ D z v w} (hD : IsReturn d ψ P ζ D)
    (h : IsMode d ψ P ζ z v w) {a b} (ha : Represents a (v 0)) (hb : Represents b (w 0)) :
    rotatePair z (a, b) = (D a, D b) := by
  have ret {u : ℝ → Spin → Profile} {x y : X} (η : ℝ → Field) (hu : ∀ t, IsBdGAt d ψ η u t)
      (hx : Represents x (u 0)) (hy : Represents y (conj ζ • u P)) : y = D x :=
    (hD _ _).mp (subset_closure ⟨η, u, fun t _ => hu t, hx, hy⟩)
  obtain ⟨η, hv⟩ := h.real_solution
  obtain ⟨θ, hw⟩ := h.imag_solution
  have hz : conj ζ * ζ = 1 := by simp [Complex.conj_mul', h.phase_norm]
  have h₁ : (rotatePair z (a, b)).1 = D a := by
    apply ret η hv ha
    have e : conj ζ • v P = z.re • v 0 - z.im • w 0 := by
      funext i; simpa [smul_smul, hz] using congrArg (conj ζ • ·) (h.real_return 0 i)
    rw [e]; exact represents_sub (represents_real ha _) (represents_real hb _)
  have h₂ : (rotatePair z (a, b)).2 = D b := by
    apply ret θ hw hb
    have e : conj ζ • w P = z.im • v 0 + z.re • w 0 := by
      funext i; simpa [smul_smul, hz] using congrArg (conj ζ • ·) (h.imag_return 0 i)
    rw [e]; exact represents_add (represents_real ha _) (represents_real hb _)
  exact Prod.ext h₁ h₂

/-- A strong differential mode gives an explicit eigenvector in the doubled amplitude space. -/
lemma doubled_eigen_of_mode {d ψ P ζ D z v w} (hD : IsReturn d ψ P ζ D)
    (h : IsMode d ψ P ζ z v w) {a b} (ha : Represents a (v 0)) (hb : Represents b (w 0)) :
    doubled D (pack (a, b)) = z • pack (a, b) := by
  rw [doubled_pack, ← pack_rotate]
  exact congrArg pack (rotatePair_eq_of_mode hD h ha hb).symm

/-- Strong differential Floquet modes are spectral values of every bounded extension
of their period evolution. -/
lemma spectrum_of_mode {d ψ P ζ D z v w} (hD : IsReturn d ψ P ζ D) (h : IsMode d ψ P ζ z v w) :
    z ∈ spectrum ℂ (doubled D) := by
  obtain ⟨η₀, hη₀⟩ := h.real_solution
  obtain ⟨θ₀, hθ₀⟩ := h.imag_solution
  obtain ⟨a, ha⟩ := exists_amplitude (hη₀ 0)
  obtain ⟨b, hb⟩ := exists_amplitude (hθ₀ 0)
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective, transfer_bijective]
  intro hi
  have hr := rotatePair_eq_of_mode hD h ha hb
  have eq : block D z (a, b) = block D z 0 := by
    change (rotatePair z (a, b) - (D a, D b)) = _
    rw [hr, sub_self]
    simp [block, rotatePair]
  have hh := hi.1 eq
  have hx : a = 0 := congrArg Prod.fst hh
  have hy : b = 0 := congrArg Prod.snd hh
  subst a; subst b
  simpa [of_zero ha, of_zero hb, kinetic] using h.nonzero

/-- The phase symmetry forces a spectral value on every nonzero relative-periodic
background with a well-posed bounded return in ordinary L². -/
lemma neutral_spectrum {d ψ P ζ D u} (hD : IsReturn d ψ P ζ D)
    (h : ∀ t, IsStrongAt d ψ u t) (hP : 0 < P) (hfield : Function.Periodic d.zeeman P)
    (hz : ‖ζ‖ = 1) (hp : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i)
    (hn : ∃ i, u 0 i ≠ 0) : 1 ∈ spectrum ℂ (doubled D) := by
  obtain ⟨_, _, hm⟩ := one_mem_pointSpectrum h hP hfield hz hp hn
  exact spectrum_of_mode hD hm

/-! ## D. Reconstruction from strong return data -/

/-- A dense set of initial data and a uniform energy estimate on finite real
superpositions of one-period records construct a unique bounded monodromy. -/
lemma existsUnique_return {d ψ P ζ}
    (hd : Dense (Prod.fst '' strongReturns d ψ P ζ))
    {C : ℝ} (hb : ∀ p ∈ Submodule.span ℝ (strongReturns d ψ P ζ), ‖p.2‖ ≤ C * ‖p.1‖) :
    ∃! D : X →L[ℝ] X, IsReturn d ψ P ζ D := by
  let S := strongReturns d ψ P ζ
  let G := Submodule.span ℝ S
  let e : G →ₗ[ℝ] X := (LinearMap.fst ℝ X X).comp G.subtype
  let f : G →ₗ[ℝ] X := (LinearMap.snd ℝ X X).comp G.subtype
  have ed : DenseRange e := hd.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, Submodule.subset_span hp⟩, rfl⟩)
  let D := f.extendOfNorm e
  have he (p) (hp : p ∈ S) : D p.1 = p.2 :=
    LinearMap.extendOfNorm_eq ed ⟨C, fun v => hb v v.property⟩ ⟨p, Submodule.subset_span hp⟩
  have hD : IsReturn d ψ P ζ D := by
    intro x y
    constructor
    · exact fun h => closure_minimal (fun p hp => (he p hp).symm)
        (isClosed_eq continuous_snd (D.continuous.comp continuous_fst)) h
    · rintro rfl
      apply closure_minimal (s := Prod.fst '' S) (t := {x | (x, D x) ∈ returnGraph d ψ P ζ})
        (a := x) _ _ (hd x)
      · rintro _ ⟨p, hp, rfl⟩
        change (p.1, D p.1) ∈ closure S
        rw [he p hp]
        exact subset_closure hp
      · exact isClosed_closure.preimage (continuous_id.prodMk D.continuous)
  exact ⟨D, hD, fun D' h' => ContinuousLinearMap.ext fun x =>
    (hD x _).mp ((h' x _).mpr rfl)⟩

/-- Quadratic residual from initial, once-returned and twice-returned probes, in real
amplitudes. Its coefficients are evaluated without taking inverses or eigenvectors. -/
def probeResidual (z : ℂ) (x y w : X) : X :=
  (z.re ^ 2 + z.im ^ 2) • x - (2 * z.re) • y + w

private lemma pencil_apply_probe (D : X →L[ℝ] X) (z : ℂ) (x : X) :
    pencil D z x = probeResidual z x (D x) (D (D x)) := by
  simp [pencil, probeResidual, pow_two, add_smul]
  module

/-- Full spectral test on a dense sequence of wave packets. The two alternatives
detect arbitrarily poor lower bounds and a missing open ball in the residual range.
Both tests use only observed amplitudes after zero, one and two returns. -/
lemma spectrum_from_probes (D : X →L[ℝ] X) (s : ℕ → X) (hs : DenseRange s) (z : ℂ) :
    let r := fun n => probeResidual z (s n) (D (s n)) (D (D (s n)))
    z ∈ spectrum ℂ (doubled D) ↔
      (∀ C : ℝ≥0, ∃ i j, (C : ℝ) * dist (r i) (r j) < dist (s i) (s j)) ∨
      (∃ j, ∃ ε > (0 : ℝ), ∀ i, ε ≤ dist (s j) (r i)) := by
  let A := pencil D z
  have lower (C : ℝ≥0) : AntilipschitzWith C A ↔
      ∀ i j, dist (s i) (s j) ≤ C * dist (A (s i)) (A (s j)) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    refine ⟨fun h i j => h _ _, fun h => hs.induction_on₂ ?_ h⟩
    exact isClosed_le (by fun_prop) (by fun_prop)
  have dense : A.range.topologicalClosure = ⊤ ↔
      ∀ j, ∀ ε > (0 : ℝ), ∃ i, dist (s j) (A (s i)) < ε := by
    have eq : closure (Set.range (fun i => A (s i))) = closure (Set.range A) := by
      apply Set.Subset.antisymm
      · exact closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨s i, rfl⟩)
      · apply closure_minimal _ isClosed_closure
        rintro _ ⟨x, rfl⟩
        exact hs.induction_on x (isClosed_closure.preimage A.continuous)
          (fun i => subset_closure ⟨i, rfl⟩)
    constructor
    · intro hd j ε hε
      have hx : s j ∈ closure (Set.range (fun i => A (s i))) := by
        rw [eq]; change s j ∈ A.range.topologicalClosure; simp [hd]
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hx ε hε
      exact ⟨i, hi⟩
    · intro hd
      apply top_unique
      intro x _
      change x ∈ closure (Set.range A)
      rw [← eq]
      exact hs.induction_on x isClosed_closure (fun j => Metric.mem_closure_iff.mpr fun ε he => by
        obtain ⟨i, hi⟩ := hd j ε he
        exact ⟨_, ⟨i, rfl⟩, hi⟩)
  simp only [← pencil_apply_probe]
  rw [mem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz, dense]
  change (¬ (_ ∧ ∃ C, AntilipschitzWith C A)) ↔ _
  simp only [lower, not_and_or, not_forall, not_exists, not_le, not_lt, exists_prop]
  exact or_comm

end ColdAtoms.DipolarFloquetResolvent
