/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Lindblad
public import QuantumInfo.ForMathlib.ExpApprox
public import Physlib.Mathematics.ForMathlib.OneParameterSubgroups.Basic

/-!
# The GKLS theorem on the trace class

A bounded generator on the trace class of an arbitrary Hilbert space produces completely
positive, trace-preserving evolution exactly when it is of Lindblad form.

## i. Overview

Let `L` be a bounded operator on the trace class `𝒯₁(H)` of a Hilbert space `H`, of any
dimension. The theorem of Gorini, Kossakowski, Sudarshan and Lindblad states that
`e^{tL}` is completely positive and trace preserving for every `t ≥ 0` if and only if
`L ρ = -i[H₀, ρ] + J ρ - ½ {P, ρ}` with `H₀` and `P` self-adjoint, `J` completely positive, and
`tr (J ρ) = tr (P ρ)`.

The forward direction approximates `e^{tL}` by powers of the completely positive steps
`ρ ↦ (1 + hK) ρ (1 + hK)† + h J ρ`. The converse runs as follows.
- Differentiating at `t = 0`, the generator is conditionally completely positive: for a positive
  block `T` and vectors `v` with `Σ ⟪vᵢ, Tᵢⱼ vⱼ⟫ = 0`, `Σ ⟪vᵢ, L(Tᵢⱼ) vⱼ⟫ ≥ 0`.
  It also respects adjoints on rank-one operators.
- A unit vector `e` replaces the maximally entangled vector of the finite-dimensional proof.
  `K x = L(|x⟩⟨e|) e - ½ ⟪e, L(|e⟩⟨e|) e⟫ x` defines a bounded drift, and the remainder
  `J ρ = L ρ - K ρ - ρ K†` satisfies `J(|x⟩⟨e|) e = 0`.
- For a positive block `T` and vectors `v`, the block bordered by `⟪v, T v⟫ |e⟩⟨e|`,
  `|e⟩⟨T† v|` and `|T v⟩⟨e|` is again positive. The vector `(-e, v)` lies in its kernel. Its
  quadratic form under `J` is that of `T`, and the drift contributes nothing, so conditional
  complete positivity of `L` gives complete positivity of `J`.

No spectral decomposition of trace-class operators enters: the bordered block is the pull-back
of `T` along `(u, z) ↦ ⟪e, u⟫ v + z`.

## ii. Key results

- `TraceClass.exists_eq_exp_of_semigroup` : a norm-continuous semigroup in a Banach algebra is
  an exponential.
- `TraceClass.isCompletelyPositive_exp_masterPerturbation` : the forward direction.
- `TraceClass.exists_eq_masterPerturbation_of_isCompletelyPositive_exp` : a generator of
  completely positive maps is of Lindblad form.
- `TraceClass.gkls` : the GKLS theorem.
- `TraceClass.gkls_of_semigroup` : the GKLS theorem for norm-continuous semigroups.

## iii. Table of contents

- A. Exponentials in a Banach algebra
  - A.1. Norm-continuous semigroups
- B. Block forms
- C. Lindblad generators generate quantum channels
- D. Generators of completely positive semigroups
  - D.1. Differentiating at zero
  - D.2. The gauge-fixed drift
  - D.3. The bordered block
  - D.4. Complete positivity of the remainder
- E. The GKLS theorem

## iv. References

- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976). https://doi.org/10.1007/BF01608499
- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976). https://doi.org/10.1063/1.522979
-/

@[expose] public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open Set Filter ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace Topology

/-- A semigroup evaluated at a natural multiple `N s` is the `N`-th power of its value at `s`. -/
lemma semigroup_natCast_mul {M : Type*} [Monoid M] {T : ℝ → M} (h0 : T 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    T (N * s) = T s ^ N := by
  induction N with
  | zero => simp [h0]
  | succ N ih => rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) hs, ih, pow_succ]

/-! ## A. Exponentials in a Banach algebra -/

section Exp

variable {𝔸 E : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed condition on the difference quotients of `t ↦ F (exp (t • L))` at `0⁺` passes to
the derivative `F L`. -/
lemma mem_of_exp_smul {L : 𝔸} (F : 𝔸 →L[ℝ] E) {S : Set E} (hS : IsClosed S)
    (h : ∀ t : ℝ, 0 < t → t⁻¹ • (F (NormedSpace.exp (t • L)) - F 1) ∈ S) : F L ∈ S := by
  have ht : Tendsto (fun s : ℝ => s⁻¹ • (NormedSpace.exp (s • L) - 1)) (𝓝[>] 0) (𝓝 L) := by
    simpa using ((tendsto_smul_exp_smul_sub_one_sub L).mono_left
      (nhdsGT_le_nhdsNE 0)).add_const L
  refine hS.mem_of_tendsto ((F.continuous.tendsto L).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa only [Function.comp, map_smul, map_sub] using h t ht

/-- A closed multiplicative set containing the steps `1 + N⁻¹ A + N⁻² B` contains `exp A`. -/
lemma exp_mem_of_step [NormOneClass 𝔸] {S : Set 𝔸} (hS : IsClosed S) (hone : 1 ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (A B : 𝔸)
    (hstep : ∀ N : ℕ, 1 + (N : ℝ)⁻¹ • A + ((N : ℝ) ^ 2)⁻¹ • B ∈ S) :
    NormedSpace.exp A ∈ S := by
  have hpow (x : 𝔸) (hx : x ∈ S) (k : ℕ) : x ^ k ∈ S := by
    induction k with
    | zero => simpa using hone
    | succ k ih => simpa [pow_succ] using hmul _ ih _ hx
  exact hS.mem_of_tendsto (tendsto_pow_one_add_smul_add_smul_exp A B)
    (Eventually.of_forall fun N => hpow _ (hstep N) N)

/-! ### A.1. Norm-continuous semigroups -/

section Semigroup

variable {T : ℝ → 𝔸} (h0 : T 0 = 1) (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
include hadd

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
lemma semigroup_commute {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Commute (T s) (T t) := by
  change T s * T t = T t * T s
  rw [← hadd s t hs ht, ← hadd t s ht hs, add_comm]

omit [NormedAlgebra ℝ 𝔸] in
include h0 in
/-- A semigroup continuous at `0` takes invertible values. -/
lemma semigroup_isUnit (hc : ContinuousWithinAt T (Ici 0) 0) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (T t) := by
  have hev : ∀ᶠ s in 𝓝[Ici 0] 0, T s ∈ {x : 𝔸 | IsUnit x} :=
    hc.eventually_mem (by rw [h0]; exact Units.isOpen.mem_nhds isUnit_one)
  have hlim : Tendsto (fun N : ℕ => t / N) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t,
      Eventually.of_forall fun N => div_nonneg ht N.cast_nonneg⟩
  obtain ⟨N, hu, hN⟩ := ((hlim.eventually hev).and (eventually_ge_atTop 1)).exists
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT : T t = T (t / N) ^ N := by
    rw [← semigroup_natCast_mul h0 hadd _ (div_nonneg ht N.cast_nonneg), mul_div_cancel₀ _ hN']
  rw [hT]
  exact IsUnit.pow N hu

include h0 in
/-- **Norm-continuous semigroups are exponentials.** A semigroup `T` on `[0, ∞)` in a real
Banach algebra with `T 0 = 1`, continuous in norm, is `t ↦ exp (t • L)` for some `L`. -/
theorem exists_eq_exp_of_semigroup (hc : ContinuousOn T (Ici 0)) :
    ∃ L : 𝔸, ∀ t, 0 ≤ t → T t = NormedSpace.exp (t • L) := by
  have hu {t : ℝ} (ht : 0 ≤ t) : IsUnit (T t) :=
    semigroup_isUnit h0 hadd (hc 0 (Set.mem_Ici.mpr le_rfl)) ht
  -- `T a * (T b)⁻¹` depends only on `a - b`
  have key (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c) (hd : 0 ≤ d)
      (h : a - b = c - d) : T a * Ring.inverse (T b) = T c * Ring.inverse (T d) := by
    have h1 : T a * T d = T c * T b := by
      rw [← hadd a d ha hd, ← hadd c b hc' hb]
      congr 1
      linarith
    obtain ⟨ub, hub⟩ := hu hb
    obtain ⟨ud, hud⟩ := hu hd
    have hcomm : Commute (ub : 𝔸) (↑ud⁻¹ : 𝔸) := by
      refine Commute.units_inv_right ?_
      rw [hub, hud]
      exact semigroup_commute hadd hb hd
    rw [← hub, ← hud, Ring.inverse_unit, Ring.inverse_unit]
    calc T a * ↑ub⁻¹ = T a * ud * ↑ud⁻¹ * ↑ub⁻¹ := by simp [mul_assoc]
      _ = T c * ub * ↑ud⁻¹ * ↑ub⁻¹ := by rw [hud, hub, h1]
      _ = T c * ↑ud⁻¹ := by
        rw [mul_assoc (T c) (ub : 𝔸), hcomm.eq, ← mul_assoc, mul_assoc _ (ub : 𝔸),
          Units.mul_inv, mul_one]
  have hsplit (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  let U : ℝ → 𝔸 := fun t => T (max t 0) * Ring.inverse (T (max (-t) 0))
  have hU (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : U (a - b) = T a * Ring.inverse (T b) :=
    key _ _ _ _ (le_max_right _ _) (le_max_right _ _) ha hb (hsplit _)
  have hU₀ (t : ℝ) (ht : 0 ≤ t) : U t = T t := by
    simpa [h0] using hU t 0 ht le_rfl
  let χ : AddChar ℝ 𝔸 :=
    { toFun := U
      map_zero_eq_one' := by simpa [h0] using hU₀ 0 le_rfl
      map_add_eq_mul' := fun s t => by
        obtain ⟨ub, hub⟩ := hu (le_max_right (-s) 0)
        obtain ⟨ud, hud⟩ := hu (le_max_right (-t) 0)
        have hc1 : Commute (T (max t 0)) (↑ub⁻¹ : 𝔸) := by
          refine Commute.units_inv_right ?_
          rw [hub]
          exact semigroup_commute hadd (le_max_right _ _) (le_max_right _ _)
        have hst : s + t = (max s 0 + max t 0) - (max (-t) 0 + max (-s) 0) := by
          linarith [hsplit s, hsplit t]
        change U (s + t) = U s * U t
        rw [hst, hU _ _ (by positivity) (by positivity),
          hadd _ _ (le_max_right _ _) (le_max_right _ _),
          hadd _ _ (le_max_right _ _) (le_max_right _ _), ← hub, ← hud, ← Units.val_mul,
          Ring.inverse_unit, mul_inv_rev]
        change _ = (T (max s 0) * Ring.inverse (T (max (-s) 0))) *
          (T (max t 0) * Ring.inverse (T (max (-t) 0)))
        rw [← hub, ← hud, Ring.inverse_unit, Ring.inverse_unit, Units.val_mul]
        calc _ = T (max s 0) * (T (max t 0) * ↑ub⁻¹) * ↑ud⁻¹ := by simp only [mul_assoc]
          _ = _ := by rw [hc1.eq]; simp only [mul_assoc] }
  have hχ : Continuous χ := by
    have hp : Continuous fun t : ℝ => T (max t 0) :=
      hc.comp_continuous (continuous_id.max continuous_const) fun _ => le_max_right _ _
    have hn : Continuous fun t : ℝ => T (max (-t) 0) :=
      hc.comp_continuous (continuous_neg.max continuous_const) fun _ => le_max_right _ _
    refine hp.mul (continuous_iff_continuousAt.mpr fun t => ?_)
    exact (NormedRing.inverse_continuousAt (hu (le_max_right (-t) 0)).unit).comp_of_eq
      hn.continuousAt (hu (le_max_right (-t) 0)).unit_spec.symm
  refine ⟨deriv χ 0, fun t ht => ?_⟩
  rw [← OneParameterSubgroup.apply_eq_exp_smul_deriv χ hχ t]
  exact (hU₀ t ht).symm

end Semigroup

end Exp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## B. Block forms -/

lemma rankOneTraceClass_apply (x y w : H) :
    (rankOneTraceClass x y).1 w = ⟪y, w⟫_ℂ • x := rfl

lemma traceClass_smul_apply (c : ℂ) (X : TraceClass H) (w : H) :
    (c • X).1 w = c • X.1 w := rfl

/-- The sesquilinear form `(z, u) ↦ Σ ⟪zᵢ, Tᵢⱼ uⱼ⟫` of a finite block of trace-class operators. -/
def blockForm {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z u : Fin n → H) : ℂ :=
  ∑ i, ∑ j, ⟪z i, (T i j).1 (u j)⟫_ℂ

lemma isCompletelyPositive_iff (Φ : TraceClass H →L[ℂ] TraceClass H) :
    IsCompletelyPositive Φ ↔ ∀ n (T : Fin n → Fin n → TraceClass H), (∀ v, 0 ≤ blockForm T v v) →
      ∀ v, 0 ≤ blockForm (fun i j => Φ (T i j)) v v := Iff.rfl

lemma blockForm_add_left {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z z' u : Fin n → H) :
    blockForm T (z + z') u = blockForm T z u + blockForm T z' u := by
  simp only [blockForm, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

lemma blockForm_add_right {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z u u' : Fin n → H) :
    blockForm T z (u + u') = blockForm T z u + blockForm T z u' := by
  simp only [blockForm, Pi.add_apply, map_add, inner_add_right, Finset.sum_add_distrib]

lemma blockForm_smul_left {n : ℕ} (T : Fin n → Fin n → TraceClass H) (c : ℂ) (z u : Fin n → H) :
    blockForm T (c • z) u = starRingEnd ℂ c * blockForm T z u := by
  simp only [blockForm, Pi.smul_apply, inner_smul_left, Finset.mul_sum]

lemma blockForm_smul_right {n : ℕ} (T : Fin n → Fin n → TraceClass H) (c : ℂ) (z u : Fin n → H) :
    blockForm T z (c • u) = c * blockForm T z u := by
  simp only [blockForm, Pi.smul_apply, map_smul, inner_smul_right, Finset.mul_sum]

@[simp] lemma blockForm_zero_left {n : ℕ} (T : Fin n → Fin n → TraceClass H) (u : Fin n → H) :
    blockForm T 0 u = 0 := by
  simp [blockForm]

@[simp] lemma blockForm_zero_right {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z : Fin n → H) :
    blockForm T z 0 = 0 := by
  simp [blockForm]

/-- The block form of `Φ`-images, as a bounded linear functional of `Φ`. -/
def blockFormCLM {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z u : Fin n → H) :
    (TraceClass H →L[ℂ] TraceClass H) →L[ℂ] ℂ :=
  ∑ i, ∑ j, matrixElement (z i) (u j) ∘L ContinuousLinearMap.apply ℂ (TraceClass H) (T i j)

lemma blockFormCLM_apply {n : ℕ} (T : Fin n → Fin n → TraceClass H) (z u : Fin n → H)
    (Φ : TraceClass H →L[ℂ] TraceClass H) :
    blockFormCLM T z u Φ = blockForm (fun i j => Φ (T i j)) z u := by
  simp [blockFormCLM, blockForm, matrixElement_apply]

/-- Rank-one blocks `|xᵢ⟩⟨xⱼ|` are positive. -/
lemma blockForm_rankOne_nonneg {n : ℕ} (x : Fin n → H) (v : Fin n → H) :
    0 ≤ blockForm (fun i j => rankOneTraceClass (x i) (x j)) v v := by
  have h : blockForm (fun i j => rankOneTraceClass (x i) (x j)) v v =
      starRingEnd ℂ (∑ j, ⟪x j, v j⟫_ℂ) * ∑ j, ⟪x j, v j⟫_ℂ := by
    simp only [blockForm, rankOneTraceClass_apply, inner_smul_right, map_sum, inner_conj_symm,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

lemma isCompletelyPositive_one : IsCompletelyPositive (1 : TraceClass H →L[ℂ] TraceClass H) :=
  fun _ _ h => h

lemma isClosed_setOf_isCompletelyPositive :
    IsClosed {Φ : TraceClass H →L[ℂ] TraceClass H | IsCompletelyPositive Φ} := by
  have h : {Φ : TraceClass H →L[ℂ] TraceClass H | IsCompletelyPositive Φ} =
      ⋂ (n : ℕ), ⋂ (T : Fin n → Fin n → TraceClass H),
        ⋂ (_ : ∀ v, 0 ≤ blockForm T v v), ⋂ (v : Fin n → H), {Φ | 0 ≤ blockFormCLM T v v Φ} := by
    ext Φ
    simp [isCompletelyPositive_iff, blockFormCLM_apply]
  rw [h]
  exact isClosed_iInter fun n => isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_iInter fun v =>
    isClosed_le continuous_const (blockFormCLM T v v).continuous

/-! ## C. Lindblad generators generate quantum channels -/

/-- Left multiplier `-i H₀ - ½ P` in the drift part of a Lindblad generator. -/
def lindbladDrift (H₀ P : H →L[ℂ] H) : H →L[ℂ] H := (-Complex.I) • H₀ - (2 : ℂ)⁻¹ • P

lemma masterPerturbation_eq_lindbladDrift (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀)
    (hP : IsSelfAdjoint P) (J : TraceClass H →L[ℂ] TraceClass H) (T : TraceClass H) :
    (masterPerturbation H₀ P J T).1 =
      lindbladDrift H₀ P * T.1 + T.1 * star (lindbladDrift H₀ P) + (J T).1 := by
  rw [← operatorMap_apply (masterPerturbation H₀ P J T)]
  simp only [masterPerturbation, sub_apply, smul_apply, add_apply, map_sub, map_add, map_smul,
    operatorMap_apply, sandwich_apply, one_mul, mul_one, lindbladDrift, star_sub, star_smul,
    hH.star_eq, hP.star_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, map_inv₀, map_ofNat]
  module

/-- One step of the product formula is a Kraus conjugation plus a multiple of the gain. -/
lemma one_add_smul_masterPerturbation (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀)
    (hP : IsSelfAdjoint P) (J : TraceClass H →L[ℂ] TraceClass H) (h : ℝ) :
    1 + h • masterPerturbation H₀ P J + h ^ 2 • kraus (lindbladDrift H₀ P) =
      kraus (1 + (h : ℂ) • lindbladDrift H₀ P) + (h : ℂ) • J := by
  ext1 T
  apply Subtype.ext
  rw [← operatorMap_apply, ← operatorMap_apply]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), add_apply, smul_apply, one_apply_eq_self,
    map_add,
    map_smul, operatorMap_apply, masterPerturbation_eq_lindbladDrift H₀ P hH hP, kraus_apply,
    star_add, star_one, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add, add_mul,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  module

lemma nontrivial_traceClass [Nontrivial H] : Nontrivial (TraceClass H) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨⟨rankOneTraceClass x x, 0, fun h => hx ?_⟩⟩
  have h' := congrArg (fun T : TraceClass H => inner ℂ x (T.1 x)) h
  simp only [rankOneTraceClass_apply, inner_smul_right, inner_self_eq_norm_sq_to_K] at h'
  change (‖x‖ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 = inner ℂ x ((0 : H →L[ℂ] H) x) at h'
  simpa using h'

lemma isCompletelyPositive_of_subsingleton [Subsingleton H]
    (Φ : TraceClass H →L[ℂ] TraceClass H) : IsCompletelyPositive Φ := by
  intro n T _ v
  simp [Subsingleton.elim (v _) 0]

/-- **Forward direction, positivity.** A Lindblad generator with completely positive gain
generates completely positive maps. -/
lemma isCompletelyPositive_exp_masterPerturbation (H₀ P : H →L[ℂ] H) (hH : IsSelfAdjoint H₀)
    (hP : IsSelfAdjoint P) {J : TraceClass H →L[ℂ] TraceClass H} (hJ : IsCompletelyPositive J)
    {t : ℝ} (ht : 0 ≤ t) :
    IsCompletelyPositive (NormedSpace.exp (t • masterPerturbation H₀ P J)) := by
  cases subsingleton_or_nontrivial H with
  | inl _ => exact isCompletelyPositive_of_subsingleton _
  | inr _ =>
    have := nontrivial_traceClass (H := H)
    refine exp_mem_of_step isClosed_setOf_isCompletelyPositive isCompletelyPositive_one
      (fun x hx y hy => hx.comp hy) _ (t ^ 2 • kraus (lindbladDrift H₀ P)) fun N => ?_
    have hh : 0 ≤ (N : ℝ)⁻¹ * t := by positivity
    have heq : 1 + (N : ℝ)⁻¹ • t • masterPerturbation H₀ P J +
        ((N : ℝ) ^ 2)⁻¹ • t ^ 2 • kraus (lindbladDrift H₀ P) =
        1 + ((N : ℝ)⁻¹ * t) • masterPerturbation H₀ P J +
          ((N : ℝ)⁻¹ * t) ^ 2 • kraus (lindbladDrift H₀ P) := by
      rw [smul_smul, smul_smul, mul_pow, inv_pow]
    change IsCompletelyPositive _
    rw [heq, one_add_smul_masterPerturbation H₀ P hH hP]
    exact (isCompletelyPositive_kraus _).add (hJ.smul_ofReal hh)

/-- The trace of a Lindblad generator against `ρ`, for an arbitrary gain. -/
lemma tracePairing_masterPerturbation_eq (H₀ P : H →L[ℂ] H)
    (J : TraceClass H →L[ℂ] TraceClass H) (T : TraceClass H) :
    tracePairing 1 (masterPerturbation H₀ P J T) = tracePairing 1 (J T) - tracePairing P T := by
  simp only [masterPerturbation, sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul,
    tracePairing_sandwich, one_mul, mul_one, sub_self, smul_eq_mul]
  ring

/-- **Forward direction, trace.** A generator annihilating the trace generates trace-preserving
maps. -/
lemma tracePairing_exp_smul {L : TraceClass H →L[ℂ] TraceClass H}
    (hL : ∀ T, tracePairing 1 (L T) = 0) (t : ℝ) (T : TraceClass H) :
    tracePairing 1 (NormedSpace.exp (t • L) T) = tracePairing 1 T := by
  cases subsingleton_or_nontrivial H with
  | inl _ =>
    have : Subsingleton (TraceClass H) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim (NormedSpace.exp (t • L) T) T]
  | inr _ =>
    have := nontrivial_traceClass (H := H)
    let S : Set (TraceClass H →L[ℂ] TraceClass H) :=
      {Φ | ∀ T, tracePairing 1 (Φ T) = tracePairing 1 T}
    have hS : IsClosed S := by
      have h : S = ⋂ T, {Φ | (tracePairing 1).comp (ContinuousLinearMap.apply ℂ _ T) Φ =
          tracePairing 1 T} := by
        ext Φ
        simp [S]
      rw [h]
      exact isClosed_iInter fun T => isClosed_eq (ContinuousLinearMap.continuous _)
        continuous_const
    refine exp_mem_of_step hS (fun T => rfl) (fun x hx y hy T => (hx _).trans (hy T)) (t • L) 0
      (fun N T => ?_) T
    simp [hL]

/-! ## D. Generators of completely positive semigroups -/

/-! ### D.1. Differentiating at zero -/

section Generator

variable {L : TraceClass H →L[ℂ] TraceClass H}
  (hL : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L)))
include hL

/-- **Conditional complete positivity.** On a positive block whose form vanishes at `v`, the
generator has nonnegative form at `v`. -/
lemma blockForm_generator_nonneg {n : ℕ} {T : Fin n → Fin n → TraceClass H}
    (hT : ∀ w, 0 ≤ blockForm T w w) {v : Fin n → H} (hv : blockForm T v v = 0) :
    0 ≤ blockForm (fun i j => L (T i j)) v v := by
  let F := (blockFormCLM T v v).restrictScalars ℝ
  have h := mem_of_exp_smul (L := L) F (isClosed_Ici (a := (0 : ℂ))) fun t ht => by
    have h1 : F 1 = 0 := by simpa [F, blockFormCLM_apply] using hv
    have h2 : 0 ≤ F (NormedSpace.exp (t • L)) := by
      change 0 ≤ blockFormCLM T v v _
      rw [blockFormCLM_apply]
      exact hL t ht.le n T hT v
    simp only [h1, sub_zero, mem_Ici, Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr ht.le)) h2
  simpa [F, blockFormCLM_apply] using h

omit hL in
/-- Completely positive maps respect adjoints of rank-one operators. -/
lemma IsCompletelyPositive.inner_rankOne_swap {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) (x y a b : H) :
    ⟪b, (Φ (rankOneTraceClass y x)).1 a⟫_ℂ =
      starRingEnd ℂ ⟪a, (Φ (rankOneTraceClass x y)).1 b⟫_ℂ := by
  have hpos := hΦ 2 _ (blockForm_rankOne_nonneg ![x, y])
  have h1 := Complex.nonneg_iff.mp (hpos ![a, b])
  have h2 := Complex.nonneg_iff.mp (hpos ![a, Complex.I • b])
  have h3 := Complex.nonneg_iff.mp (hpos ![a, 0])
  have h4 := Complex.nonneg_iff.mp (hpos ![0, b])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, map_zero,
    inner_smul_left, inner_smul_right, inner_zero_left, inner_zero_right, Complex.conj_I,
    zero_add, add_zero] at h1 h2 h3 h4
  apply Complex.ext <;>
    simp only [Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_re]
      at h1 h2 h3 h4 ⊢ <;>
    linarith [h1.2, h2.2, h3.2, h4.2]

/-- The generator respects adjoints of rank-one operators. -/
lemma inner_generator_rankOne_swap (x y a b : H) :
    ⟪b, (L (rankOneTraceClass y x)).1 a⟫_ℂ =
      starRingEnd ℂ ⟪a, (L (rankOneTraceClass x y)).1 b⟫_ℂ := by
  let G : (TraceClass H →L[ℂ] TraceClass H) →L[ℝ] ℂ :=
    (matrixElement b a ∘L ContinuousLinearMap.apply ℂ _ (rankOneTraceClass y x)).restrictScalars ℝ -
      Complex.conjCLE.toContinuousLinearMap ∘L
        (matrixElement a b ∘L
          ContinuousLinearMap.apply ℂ _ (rankOneTraceClass x y)).restrictScalars ℝ
  have hG (Φ : TraceClass H →L[ℂ] TraceClass H) (hΦ : IsCompletelyPositive Φ) : G Φ = 0 := by
    simp [G, matrixElement_apply, hΦ.inner_rankOne_swap x y a b]
  have h := mem_of_exp_smul (L := L) G (isClosed_singleton (x := (0 : ℂ))) fun t ht => by
    simp [hG _ (hL t ht.le), hG _ isCompletelyPositive_one]
  simpa [G, matrixElement_apply, sub_eq_zero] using h

end Generator

/-! ### D.2. The gauge-fixed drift -/

/-- `x ↦ |x⟩⟨e|`, as a bounded map into the trace class. -/
def ketBra (e : H) : H →L[ℂ] TraceClass H :=
  LinearMap.mkContinuous
    { toFun := fun x => rankOneTraceClass x e
      map_add' := fun x y => by
        apply Subtype.ext
        ext w
        change ⟪e, w⟫_ℂ • (x + y) = ⟪e, w⟫_ℂ • x + ⟪e, w⟫_ℂ • y
        exact smul_add _ _ _
      map_smul' := fun c x => by
        apply Subtype.ext
        ext w
        change ⟪e, w⟫_ℂ • (c • x) = c • (⟪e, w⟫_ℂ • x)
        exact smul_comm _ _ _ }
    ‖e‖ (fun x => (rankOneTraceClass_norm_le x e).trans_eq (mul_comm _ _))

lemma ketBra_apply (e x : H) : ketBra e x = rankOneTraceClass x e := rfl

/-- The diagonal coefficient `⟪e, L(|e⟩⟨e|) e⟫` fixing the Hermitian part of the drift. -/
def gaugeConst (L : TraceClass H →L[ℂ] TraceClass H) (e : H) : ℂ :=
  ⟪e, (L (rankOneTraceClass e e)).1 e⟫_ℂ

/-- The drift `K x = L(|x⟩⟨e|) e - ½ ⟪e, L(|e⟩⟨e|) e⟫ x`. -/
def gaugeDrift (L : TraceClass H →L[ℂ] TraceClass H) (e : H) : H →L[ℂ] H :=
  ContinuousLinearMap.apply ℂ H e ∘L operatorMap ∘L L ∘L ketBra e - (gaugeConst L e / 2) • 1

lemma gaugeDrift_apply (L : TraceClass H →L[ℂ] TraceClass H) (e x : H) :
    gaugeDrift L e x = (L (rankOneTraceClass x e)).1 e - (gaugeConst L e / 2) • x := by
  simp [gaugeDrift, operatorMap_apply, ketBra_apply]

/-- The gain `J ρ = L ρ - K ρ - ρ K†` left after removing the drift. -/
def gaugeGain (L : TraceClass H →L[ℂ] TraceClass H) (e : H) :
    TraceClass H →L[ℂ] TraceClass H :=
  L - (sandwich (gaugeDrift L e) 1 + sandwich 1 (star (gaugeDrift L e)))

lemma gaugeGain_apply (L : TraceClass H →L[ℂ] TraceClass H) (e : H) (T : TraceClass H) (w : H) :
    (gaugeGain L e T).1 w = (L T).1 w - gaugeDrift L e (T.1 w) -
      T.1 ((gaugeDrift L e).adjoint w) := by
  have h : (gaugeGain L e T).1 =
      (L T).1 - (gaugeDrift L e * T.1 + T.1 * star (gaugeDrift L e)) := by
    rw [← operatorMap_apply (gaugeGain L e T)]
    simp only [gaugeGain, sub_apply, add_apply, map_sub, map_add, operatorMap_apply,
      sandwich_apply, mul_one, one_mul]
  rw [h]
  simp [ContinuousLinearMap.star_eq_adjoint, sub_sub]

section Gauge

variable {L : TraceClass H →L[ℂ] TraceClass H}
  (hL : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L)))
  {e : H} (he : ⟪e, e⟫_ℂ = 1)
include hL he

omit he in
lemma conj_gaugeConst : starRingEnd ℂ (gaugeConst L e) = gaugeConst L e :=
  (inner_generator_rankOne_swap hL e e e e).symm

omit hL in
lemma inner_gaugeDrift_self : ⟪e, gaugeDrift L e e⟫_ℂ = gaugeConst L e / 2 := by
  rw [gaugeDrift_apply, inner_sub_right, inner_smul_right, he, mul_one]
  change gaugeConst L e - _ = _
  ring

/-- The gain annihilates `e` on operators `|x⟩⟨e|`. -/
lemma gaugeGain_rankOne_apply (x : H) : (gaugeGain L e (rankOneTraceClass x e)).1 e = 0 := by
  have hK : ⟪e, (gaugeDrift L e).adjoint e⟫_ℂ = gaugeConst L e / 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_gaugeDrift_self he, map_div₀, conj_gaugeConst hL, map_ofNat]
  rw [gaugeGain_apply, rankOneTraceClass_apply, rankOneTraceClass_apply, he, one_smul, hK,
    gaugeDrift_apply]
  abel

/-- The gain has no matrix element from `e` on operators `|e⟩⟨w|`. -/
lemma inner_gaugeGain_rankOne (w y : H) :
    ⟪e, (gaugeGain L e (rankOneTraceClass e w)).1 y⟫_ℂ = 0 := by
  have h1 : ⟪e, (L (rankOneTraceClass e w)).1 y⟫_ℂ = ⟪(L (rankOneTraceClass w e)).1 e, y⟫_ℂ := by
    rw [inner_generator_rankOne_swap hL w e y e, inner_conj_symm]
  rw [gaugeGain_apply, rankOneTraceClass_apply, rankOneTraceClass_apply, inner_sub_right,
    inner_sub_right, h1]
  simp only [map_smul, inner_smul_right, he, ContinuousLinearMap.adjoint_inner_right,
    inner_gaugeDrift_self he]
  rw [gaugeDrift_apply]
  simp only [inner_sub_left, inner_smul_left, map_div₀, conj_gaugeConst hL, map_ofNat]
  ring

end Gauge

/-! ### D.3. The bordered block -/

section Border

variable {n : ℕ} (T : Fin n → Fin n → TraceClass H) (e : H) (v : Fin n → H)

/-- The block `T` bordered by `⟪v, T v⟫ |e⟩⟨e|`, `|e⟩⟨T† v|` and `|T v⟩⟨e|`. -/
def border : Fin (n + 1) → Fin (n + 1) → TraceClass H :=
  Fin.cons
    (Fin.cons (blockForm T v v • rankOneTraceClass e e)
      fun j => rankOneTraceClass e (∑ k, (T k j).1.adjoint (v k)))
    fun i => Fin.cons (rankOneTraceClass (∑ k, (T i k).1 (v k)) e) (T i)

/-- The map `(u, z) ↦ ⟪e, u⟫ v + z` along which `border` is the pull-back of `T`. -/
def borderVec (z : Fin (n + 1) → H) : Fin n → H := ⟪e, z 0⟫_ℂ • v + Fin.tail z

lemma blockForm_border (z u : Fin (n + 1) → H) :
    blockForm (border T e v) z u = blockForm T (borderVec e v z) (borderVec e v u) := by
  rw [borderVec, borderVec, blockForm_add_left, blockForm_add_right, blockForm_add_right,
    blockForm_smul_left, blockForm_smul_left, blockForm_smul_right, blockForm_smul_right]
  have hl : blockForm T v (Fin.tail u) = ∑ j, ⟪∑ k, (T k j).1.adjoint (v k), u j.succ⟫_ℂ := by
    simp only [blockForm, sum_inner, ContinuousLinearMap.adjoint_inner_left, Fin.tail]
    exact Finset.sum_comm
  have hr : blockForm T (Fin.tail z) v = ∑ i, ⟪z i.succ, ∑ k, (T i k).1 (v k)⟫_ℂ := by
    simp only [blockForm, inner_sum, Fin.tail]
  simp only [blockForm, Fin.sum_univ_succ, border, Fin.cons_zero, Fin.cons_succ,
    rankOneTraceClass_apply] at hl hr ⊢
  rw [hl, hr]
  simp only [traceClass_smul_apply, rankOneTraceClass_apply, inner_smul_right,
    ← inner_conj_symm (z 0) e, Finset.sum_add_distrib, ← Finset.mul_sum, Fin.tail]
  rw [← Finset.sum_mul]
  ring

lemma blockForm_border_nonneg (hT : ∀ w, 0 ≤ blockForm T w w) (z : Fin (n + 1) → H) :
    0 ≤ blockForm (border T e v) z z := by
  rw [blockForm_border]
  exact hT _

omit [CompleteSpace H] in
lemma borderVec_cons_neg (he : ⟪e, e⟫_ℂ = 1) : borderVec e v (Fin.cons (-e) v) = 0 := by
  simp only [borderVec, Fin.cons_zero, inner_neg_right, he, Fin.tail_cons, neg_smul, one_smul,
    neg_add_cancel]

end Border

/-! ### D.4. Complete positivity of the remainder -/

/-- The gain left after removing the gauge-fixed drift is completely positive. -/
lemma isCompletelyPositive_gaugeGain {L : TraceClass H →L[ℂ] TraceClass H}
    (hL : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L)))
    {e : H} (he : ⟪e, e⟫_ℂ = 1) : IsCompletelyPositive (gaugeGain L e) := by
  intro n T hT v
  change 0 ≤ blockForm _ v v
  set B := border T e v
  set v' : Fin (n + 1) → H := Fin.cons (-e) v
  have h0 : borderVec e v v' = 0 := borderVec_cons_neg e v he
  set K := gaugeDrift L e
  -- the drift does not contribute to the bordered form
  have hsplit : blockForm (fun i j => gaugeGain L e (B i j)) v' v' =
      blockForm (fun i j => L (B i j)) v' v' := by
    have hK : blockForm (fun i j => gaugeGain L e (B i j)) v' v' =
        blockForm (fun i j => L (B i j)) v' v' - blockForm B (fun i => K.adjoint (v' i)) v' -
          blockForm B v' (fun i => K.adjoint (v' i)) := by
      simp only [blockForm, gaugeGain_apply, inner_sub_right, Finset.sum_sub_distrib,
        ContinuousLinearMap.adjoint_inner_left, K]
    rw [hK, blockForm_border, blockForm_border, h0, blockForm_zero_right, blockForm_zero_left,
      sub_zero, sub_zero]
  -- the bordering entries do not contribute under the gain
  have hborder : blockForm (fun i j => gaugeGain L e (B i j)) v' v' =
      blockForm (fun i j => gaugeGain L e (T i j)) v v := by
    simp only [blockForm, Fin.sum_univ_succ, B, border, v', Fin.cons_zero, Fin.cons_succ,
      map_smul, traceClass_smul_apply, map_neg, inner_neg_left,
      inner_neg_right, gaugeGain_rankOne_apply hL he, inner_gaugeGain_rankOne hL he,
      smul_zero, inner_zero_right, neg_zero, Finset.sum_const_zero, zero_add]
  rw [← hborder, hsplit]
  refine blockForm_generator_nonneg hL (blockForm_border_nonneg T e v hT) ?_
  rw [blockForm_border, h0, blockForm_zero_left]

/-! ## E. The GKLS theorem -/

/-- The generator equals the Lindblad generator built from its gauge-fixed drift and gain. -/
lemma eq_masterPerturbation_gauge (L : TraceClass H →L[ℂ] TraceClass H) (e : H) :
    L = masterPerturbation ((Complex.I / 2) • (gaugeDrift L e - star (gaugeDrift L e)))
      (-(gaugeDrift L e + star (gaugeDrift L e))) (gaugeGain L e) := by
  ext1 T
  apply Subtype.ext
  rw [← operatorMap_apply (masterPerturbation _ _ _ T)]
  simp only [masterPerturbation, gaugeGain, sub_apply, smul_apply, add_apply, map_sub, map_add,
    map_smul, operatorMap_apply, sandwich_apply, one_mul, mul_one, smul_sub, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, add_mul, mul_add, smul_neg, smul_add]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **Converse direction.** A bounded generator of completely positive maps is of Lindblad form
`ρ ↦ -i[H₀, ρ] + J ρ - ½ {P, ρ}` with `J` completely positive. -/
theorem exists_eq_masterPerturbation_of_isCompletelyPositive_exp
    {L : TraceClass H →L[ℂ] TraceClass H}
    (hL : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L))) :
    ∃ H₀ P : H →L[ℂ] H, ∃ J : TraceClass H →L[ℂ] TraceClass H,
      IsSelfAdjoint H₀ ∧ IsSelfAdjoint P ∧ IsCompletelyPositive J ∧
        L = masterPerturbation H₀ P J := by
  cases subsingleton_or_nontrivial H with
  | inl _ =>
    have : Subsingleton (TraceClass H) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ⟨0, 0, 0, IsSelfAdjoint.zero _, IsSelfAdjoint.zero _,
      isCompletelyPositive_of_subsingleton _, Subsingleton.elim _ _⟩
  | inr _ =>
    obtain ⟨e, hn⟩ := exists_norm_eq H zero_le_one
    have he : ⟪e, e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hn]
      simp
    refine ⟨_, _, gaugeGain L e, ?_, ?_, isCompletelyPositive_gaugeGain hL he,
      eq_masterPerturbation_gauge L e⟩
    · rw [IsSelfAdjoint, star_smul, star_sub, star_star, ← neg_sub, smul_neg, ← neg_smul]
      congr 1
      norm_num [Complex.ext_iff]
    · rw [IsSelfAdjoint, star_neg, star_add, star_star, add_comm]

/-- **The GKLS theorem.** A bounded operator `L` on the trace class generates completely
positive, trace-preserving maps `e^{tL}` for all `t ≥ 0` if and only if it is a Lindblad
generator whose gain has effect `P`. -/
theorem gkls (L : TraceClass H →L[ℂ] TraceClass H) :
    (∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L)) ∧
        ∀ T, tracePairing 1 (NormedSpace.exp (t • L) T) = tracePairing 1 T) ↔
      ∃ H₀ P : H →L[ℂ] H, ∃ J : TraceClass H →L[ℂ] TraceClass H,
        IsSelfAdjoint H₀ ∧ IsSelfAdjoint P ∧ IsCompletelyPositive J ∧
          (∀ T, tracePairing 1 (J T) = tracePairing P T) ∧ L = masterPerturbation H₀ P J := by
  constructor
  · intro h
    obtain ⟨H₀, P, J, hH, hP, hJ, rfl⟩ :=
      exists_eq_masterPerturbation_of_isCompletelyPositive_exp fun t ht => (h t ht).1
    refine ⟨H₀, P, J, hH, hP, hJ, fun T => ?_, rfl⟩
    have h0 := mem_of_exp_smul (L := masterPerturbation H₀ P J)
      (((tracePairing 1).comp (ContinuousLinearMap.apply ℂ _ T)).restrictScalars ℝ)
      (isClosed_singleton (x := (0 : ℂ))) fun t ht => by simp [(h t ht.le).2 T]
    simp only [mem_singleton_iff, coe_restrictScalars', coe_comp, Function.comp_apply,
      apply_apply, tracePairing_masterPerturbation_eq, sub_eq_zero] at h0
    exact h0
  · rintro ⟨H₀, P, J, hH, hP, hJ, hTP, rfl⟩ t ht
    exact ⟨isCompletelyPositive_exp_masterPerturbation H₀ P hH hP hJ ht,
      tracePairing_exp_smul (tracePairing_masterPerturbation H₀ P J hTP) t⟩

/-- **The GKLS theorem for norm-continuous semigroups.** A norm-continuous semigroup of
completely positive, trace-preserving maps on the trace class is `t ↦ e^{tL}` for a Lindblad
generator `L`, and every such exponential is a semigroup of this kind. -/
theorem gkls_of_semigroup (T : ℝ → TraceClass H →L[ℂ] TraceClass H) (h0 : T 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t) (hc : ContinuousOn T (Ici 0)) :
    (∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (T t) ∧
        ∀ ρ, tracePairing 1 (T t ρ) = tracePairing 1 ρ) ↔
      ∃ H₀ P : H →L[ℂ] H, ∃ J : TraceClass H →L[ℂ] TraceClass H,
        IsSelfAdjoint H₀ ∧ IsSelfAdjoint P ∧ IsCompletelyPositive J ∧
          (∀ ρ, tracePairing 1 (J ρ) = tracePairing P ρ) ∧
            ∀ t : ℝ, 0 ≤ t → T t = NormedSpace.exp (t • masterPerturbation H₀ P J) := by
  obtain ⟨L, hL⟩ := exists_eq_exp_of_semigroup h0 hadd hc
  constructor
  · intro h
    obtain ⟨H₀, P, J, hH, hP, hJ, hTP, rfl⟩ := (gkls L).mp fun t ht => hL t ht ▸ h t ht
    exact ⟨H₀, P, J, hH, hP, hJ, hTP, hL⟩
  · rintro ⟨H₀, P, J, hH, hP, hJ, hTP, hT⟩ t ht
    rw [hT t ht]
    exact (gkls _).mpr ⟨H₀, P, J, hH, hP, hJ, hTP, rfl⟩ t ht

end PhyslibAlpha.ProbabilisticTheory.TraceClass
