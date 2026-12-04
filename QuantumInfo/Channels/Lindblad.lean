/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import QuantumInfo.Channels.Unbundled
public import QuantumInfo.ForMathlib.ExpApprox
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The GKLS theorem for finite-dimensional quantum Markov semigroups

A generator produces completely positive, trace-preserving evolution exactly when it is of
Lindblad form.

## i. Overview

For a linear map `L` on `d × d` complex matrices, let `e^{tL}` be the semigroup it generates.
The Gorini–Kossakowski–Sudarshan–Lindblad theorem states that `e^{tL}` is completely positive
and trace preserving for every `t ≥ 0` if and only if
`L ρ = -i[H, ρ] + Σ_k (V_k ρ V_kᴴ - ½ {V_kᴴ V_k, ρ})` for a Hermitian `H` and some family `V`.

Both directions run through the decomposition `L = Φ + (ρ ↦ K ρ + ρ Kᴴ)` with `Φ` completely
positive.
- Forward: the one-step map `1 + hL + h² (ρ ↦ K ρ Kᴴ)` equals `ρ ↦ (1 + hK) ρ (1 + hK)ᴴ + h Φ ρ`
  and is completely positive. Its `N`-th power at `h = t / N` tends to `e^{tL}`.
- Backward: differentiating the Choi matrix of `e^{tL}` at `t = 0` shows that the Choi matrix
  of `L` is positive on vectors orthogonal to the maximally entangled vector `Ω`. Removing the
  rank-two part of the Choi matrix along `Ω` leaves a positive matrix, which gives `Φ`; the
  rank-two part gives `K`. Trace preservation fixes the Hermitian part of `K`.

## ii. Key results

- `MatrixMap.lindbladian` : the Lindblad generator built from `H` and `V`.
- `MatrixMap.evolution` : the semigroup `e^{tL}`, through the transfer matrix.
- `MatrixMap.gkls` : the GKLS theorem.

## iii. Table of contents

- A. Lindblad generators
- B. The generated semigroup
- C. Lindblad generators give quantum channels
- D. Generators of quantum channels are of Lindblad form
  - D.1. Conditional complete positivity
  - D.2. Decomposition of the generator
- E. The GKLS theorem

## iv. References

- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976). https://doi.org/10.1063/1.522979
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976). https://doi.org/10.1007/BF01608499
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology Matrix

namespace MatrixMap

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## A. Lindblad generators -/

/-- The map `ρ ↦ X ρ Y`. -/
noncomputable def sandwich (X Y : Matrix d d ℂ) : MatrixMap d d ℂ :=
  LinearMap.mulLeft ℂ X ∘ₗ LinearMap.mulRight ℂ Y

@[simp]
lemma sandwich_apply (X Y ρ : Matrix d d ℂ) : sandwich X Y ρ = X * ρ * Y := by
  simp [sandwich, Matrix.mul_assoc]

lemma sandwich_sum_left {κ : Type*} (t : Finset κ) (X : κ → Matrix d d ℂ) (Y : Matrix d d ℂ) :
    sandwich (∑ i ∈ t, X i) Y = ∑ i ∈ t, sandwich (X i) Y :=
  LinearMap.ext fun ρ => by simp [Matrix.sum_mul]

lemma sandwich_sum_right {κ : Type*} (t : Finset κ) (X : Matrix d d ℂ) (Y : κ → Matrix d d ℂ) :
    sandwich X (∑ i ∈ t, Y i) = ∑ i ∈ t, sandwich X (Y i) :=
  LinearMap.ext fun ρ => by simp [Matrix.mul_sum]

lemma sandwich_smul_left (c : ℂ) (X Y : Matrix d d ℂ) :
    sandwich (c • X) Y = c • sandwich X Y :=
  LinearMap.ext fun ρ => by simp

lemma sandwich_smul_right (c : ℂ) (X Y : Matrix d d ℂ) :
    sandwich X (c • Y) = c • sandwich X Y :=
  LinearMap.ext fun ρ => by simp

lemma sandwich_sum_smul {κ κ' : Type*} [Fintype κ] [Fintype κ'] (a : κ → ℂ)
    (X : κ → Matrix d d ℂ) (b : κ' → ℂ) (Y : κ' → Matrix d d ℂ) :
    sandwich (∑ i, a i • X i) (∑ j, b j • Y j) = ∑ i, ∑ j, (a i * b j) • sandwich (X i) (Y j) := by
  simp only [sandwich_sum_left, sandwich_sum_right, sandwich_smul_left, sandwich_smul_right,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The drift part `ρ ↦ K ρ + ρ Kᴴ` of a Lindblad generator. -/
@[simps]
def leftRight (K : Matrix d d ℂ) : MatrixMap d d ℂ where
  toFun ρ := K * ρ + ρ * Kᴴ
  map_add' x y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r x := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

omit [DecidableEq d] in
lemma of_kraus_apply {ι : Type*} [Fintype ι] (V : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    of_kraus V V ρ = ∑ k, V k * ρ * (V k)ᴴ := by
  simp [of_kraus]

/-- The Lindblad generator `ρ ↦ -i[H, ρ] + Σ_k (V_k ρ V_kᴴ - ½ {V_kᴴ V_k, ρ})`, written as the
jump part `Σ_k V_k ρ V_kᴴ` plus the drift with `K = -iH - ½ Σ_k V_kᴴ V_k`. -/
noncomputable def lindbladian {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (V : ι → Matrix d d ℂ) :
    MatrixMap d d ℂ :=
  of_kraus V V + leftRight (-Complex.I • H - (2 : ℂ)⁻¹ • ∑ k, (V k)ᴴ * V k)

omit [DecidableEq d] in
/-- The Lindblad generator in its usual form. -/
lemma lindbladian_apply {ι : Type*} [Fintype ι] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    lindbladian H V ρ = -Complex.I • (H * ρ - ρ * H) +
      ∑ k, (V k * ρ * (V k)ᴴ - (2 : ℂ)⁻¹ • ((V k)ᴴ * V k * ρ + ρ * ((V k)ᴴ * V k))) := by
  simp only [lindbladian, LinearMap.add_apply, of_kraus_apply, leftRight_apply,
    conjTranspose_sub, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, hH.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib, Finset.smul_sum,
    Complex.star_def, map_neg, Complex.conj_I, map_inv₀, map_ofNat, neg_neg, smul_add]
  simp only [Finset.sum_add_distrib, smul_sub, neg_smul]
  abel

omit [DecidableEq d] in
/-- Pairing with the trace: the trace of `(Φ + drift) ρ` is the trace of
`(Σ_k V_kᴴ V_k + K + Kᴴ) ρ`. -/
lemma trace_of_kraus_add_leftRight {ι : Type*} [Fintype ι] (V : ι → Matrix d d ℂ)
    (K ρ : Matrix d d ℂ) :
    ((of_kraus V V + leftRight K) ρ).trace = ((∑ k, (V k)ᴴ * V k + K + Kᴴ) * ρ).trace := by
  simp only [LinearMap.add_apply, of_kraus_apply, leftRight_apply, Matrix.add_mul,
    Finset.sum_mul, trace_add, Matrix.trace_sum]
  rw [trace_mul_comm ρ Kᴴ, add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun k _ => trace_mul_cycle _ _ _

/-- A matrix whose products with every matrix are traceless is zero. -/
lemma eq_zero_of_forall_trace_mul_eq_zero {M : Matrix d d ℂ} (h : ∀ ρ, (M * ρ).trace = 0) :
    M = 0 := by
  ext i j
  simpa [trace_mul_single] using h (Matrix.single j i 1)

omit [DecidableEq d] in
/-- Lindblad generators are traceless. -/
lemma trace_lindbladian {ι : Type*} [Fintype ι] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) : (lindbladian H V ρ).trace = 0 := by
  rw [lindbladian, trace_of_kraus_add_leftRight]
  have hs : (∑ k, (V k)ᴴ * V k)ᴴ = ∑ k, (V k)ᴴ * V k := by
    simp [conjTranspose_sum, conjTranspose_mul]
  have h0 : ∑ k, (V k)ᴴ * V k + (-Complex.I • H - (2 : ℂ)⁻¹ • ∑ k, (V k)ᴴ * V k) +
      (-Complex.I • H - (2 : ℂ)⁻¹ • ∑ k, (V k)ᴴ * V k)ᴴ = 0 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hs, hH.eq]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, map_inv₀, map_ofNat]
    module
  rw [h0, Matrix.zero_mul, trace_zero]

/-! ## B. The generated semigroup -/

/-- The semigroup `e^{tL}`, defined by exponentiating the transfer matrix of `L`. -/
noncomputable def evolution (L : MatrixMap d d ℂ) (t : ℝ) : MatrixMap d d ℂ :=
  toMatrix.symm (NormedSpace.exp (t • toMatrix L))

lemma toMatrix_symm_one : (toMatrix.symm 1 : MatrixMap d d ℂ) = id d ℂ :=
  toMatrix.symm_apply_eq.mpr (LinearMap.toMatrix_id _).symm

lemma toMatrix_symm_mul (X Y : Matrix (d × d) (d × d) ℂ) :
    (toMatrix.symm (X * Y) : MatrixMap d d ℂ) = toMatrix.symm X ∘ₗ toMatrix.symm Y := by
  apply toMatrix.injective
  rw [toMatrix_comp]
  simp

lemma evolution_zero (L : MatrixMap d d ℂ) : evolution L 0 = id d ℂ := by
  simp [evolution, NormedSpace.exp_zero, toMatrix_symm_one]

/-- The semigroup law `e^{(s+t)L} = e^{sL} e^{tL}`. -/
lemma evolution_add (L : MatrixMap d d ℂ) (s t : ℝ) :
    evolution L (s + t) = evolution L s ∘ₗ evolution L t := by
  rw [evolution, add_smul, Matrix.exp_add_of_commute _ _
    ((Commute.refl (toMatrix L)).smul_left s |>.smul_right t), toMatrix_symm_mul]
  rfl

/-- A closed set of matrices that is closed under products and contains `1` and the one-step
maps `1 + N⁻¹ A + N⁻² B` contains `exp A`. -/
lemma exp_mem_of_one_add_smul_add_smul_mem {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n ℂ)} (hS : IsClosed S) (hone : 1 ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (A B : Matrix n n ℂ)
    (hstep : ∀ N : ℕ, 1 + (N : ℝ)⁻¹ • A + ((N : ℝ) ^ 2)⁻¹ • B ∈ S) :
    NormedSpace.exp A ∈ S := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rwa [show NormedSpace.exp A = 1 from Matrix.ext fun i => isEmptyElim i]
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hpow (x : Matrix n n ℂ) (hx : x ∈ S) (k : ℕ) : x ^ k ∈ S := by
    induction k with
    | zero => simpa using hone
    | succ k ih => simpa [pow_succ] using hmul _ ih _ hx
  exact hS.mem_of_tendsto (tendsto_pow_one_add_smul_add_smul_exp A B)
    (Eventually.of_forall fun N => hpow _ (hstep N) N)

/-- The linear map sending a transfer matrix to the Choi matrix of the same map. -/
noncomputable def choiOfTransfer : Matrix (d × d) (d × d) ℂ →ₗ[ℂ] Matrix (d × d) (d × d) ℂ :=
  (choi_equiv : MatrixMap d d ℂ ≃ₗ[ℂ] _).toLinearMap ∘ₗ
    (toMatrix : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap

lemma choiOfTransfer_apply (X : Matrix (d × d) (d × d) ℂ) :
    choiOfTransfer X = (toMatrix.symm X : MatrixMap d d ℂ).choi_matrix := rfl

lemma isClosed_setOf_isCompletelyPositive :
    IsClosed {X : Matrix (d × d) (d × d) ℂ |
      (toMatrix.symm X : MatrixMap d d ℂ).IsCompletelyPositive} := by
  simp_rw [choi_PSD_iff_CP_map, ← choiOfTransfer_apply]
  exact isClosed_setOfPred_posSemidef.preimage
    (LinearMap.continuous_of_finiteDimensional choiOfTransfer)

lemma isClosed_setOf_isTracePreserving :
    IsClosed {X : Matrix (d × d) (d × d) ℂ |
      (toMatrix.symm X : MatrixMap d d ℂ).IsTracePreserving} := by
  simp only [IsTracePreserving, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
  exact LinearMap.continuous_of_finiteDimensional ((traceLinearMap d ℂ ℂ) ∘ₗ
    (LinearMap.applyₗ x) ∘ₗ (toMatrix : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap)

/-! ## C. Lindblad generators give quantum channels -/

/-- The one-step map of `Φ + drift` is a conjugation plus a multiple of `Φ`. -/
lemma id_add_smul_add_smul_conj (Φ : MatrixMap d d ℂ) (K : Matrix d d ℂ) (h : ℝ) :
    id d ℂ + (h : ℂ) • (Φ + leftRight K) + ((h : ℂ) ^ 2) • conj K =
      conj (1 + (h : ℂ) • K) + (h : ℂ) • Φ := by
  ext1 ρ
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, leftRight_apply,
    conj_apply, conjTranspose_add, conjTranspose_one, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
  module

/-- The transfer matrix of the one-step map at step size `h = t / N`. -/
lemma toMatrix_symm_step (L Q : MatrixMap d d ℂ) (t : ℝ) (N : ℕ) :
    (toMatrix.symm (1 + (N : ℝ)⁻¹ • t • toMatrix L + ((N : ℝ) ^ 2)⁻¹ • t ^ 2 • toMatrix Q) :
      MatrixMap d d ℂ) =
      id d ℂ + (((N : ℝ)⁻¹ * t : ℝ) : ℂ) • L + ((((N : ℝ)⁻¹ * t : ℝ) : ℂ) ^ 2) • Q := by
  rw [smul_smul, smul_smul, show ((N : ℝ) ^ 2)⁻¹ * t ^ 2 = ((N : ℝ)⁻¹ * t) ^ 2 by ring]
  simp only [map_add, toMatrix_symm_one, ← Complex.coe_smul, map_smul,
    LinearEquiv.symm_apply_apply, Complex.ofReal_pow]

/-- **Forward direction, positivity.** If `Φ` is completely positive, then `Φ + drift`
generates completely positive maps for all `t ≥ 0`. -/
lemma isCompletelyPositive_evolution {Φ : MatrixMap d d ℂ} (hΦ : Φ.IsCompletelyPositive)
    (K : Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (evolution (Φ + leftRight K) t).IsCompletelyPositive := by
  set S := {X : Matrix (d × d) (d × d) ℂ |
    (toMatrix.symm X : MatrixMap d d ℂ).IsCompletelyPositive}
  have hone : (1 : Matrix (d × d) (d × d) ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, toMatrix_symm_one]
    exact IsCompletelyPositive.id
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => by
    simp only [S, Set.mem_ofPred_eq, toMatrix_symm_mul] at *
    exact hy.comp hx
  refine exp_mem_of_one_add_smul_add_smul_mem isClosed_setOf_isCompletelyPositive hone hmul
    _ (t ^ 2 • toMatrix (conj K)) fun N => ?_
  have hh : (0 : ℝ) ≤ (N : ℝ)⁻¹ * t := by positivity
  simp only [Set.mem_ofPred_eq, toMatrix_symm_step, id_add_smul_add_smul_conj]
  exact (conj_isCompletelyPositive _).add (hΦ.smul (Complex.zero_le_real.mpr hh))

/-- **Forward direction, trace.** A traceless generator gives trace-preserving maps. -/
lemma isTracePreserving_evolution {L : MatrixMap d d ℂ} (hL : ∀ ρ, (L ρ).trace = 0) (t : ℝ) :
    (evolution L t).IsTracePreserving := by
  set S := {X : Matrix (d × d) (d × d) ℂ |
    (toMatrix.symm X : MatrixMap d d ℂ).IsTracePreserving}
  have hone : (1 : Matrix (d × d) (d × d) ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, toMatrix_symm_one]
    exact IsTracePreserving.id
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => by
    simp only [S, Set.mem_ofPred_eq, toMatrix_symm_mul] at *
    exact hy.comp hx
  refine exp_mem_of_one_add_smul_add_smul_mem isClosed_setOf_isTracePreserving hone hmul
    _ (t ^ 2 • toMatrix (0 : MatrixMap d d ℂ)) fun N ρ => ?_
  rw [toMatrix_symm_step]
  simp [trace_add, trace_smul, hL]

/-! ## D. Generators of quantum channels are of Lindblad form -/

/-! ### D.1. Conditional complete positivity -/

/-- The unnormalised maximally entangled vector `Ω = Σ_i |i⟩ ⊗ |i⟩`. -/
def maxEntangled : d × d → ℂ := fun p => if p.1 = p.2 then 1 else 0

omit [Fintype d] in
lemma star_maxEntangled : star (maxEntangled : d × d → ℂ) = maxEntangled := by
  funext p
  simp only [Pi.star_apply, maxEntangled]
  split_ifs <;> simp

omit [Fintype d] in
lemma choi_matrix_id :
    (id d ℂ).choi_matrix = vecMulVec maxEntangled (star maxEntangled) := by
  rw [star_maxEntangled]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [choi_matrix, LinearMap.id_apply, Matrix.single_apply, vecMulVec_apply,
    maxEntangled]
  by_cases h1 : b = a <;> by_cases h2 : e = c <;> simp_all [eq_comm]

/-- The Choi matrix of the difference quotient `t⁻¹ (e^{tL} - 1)` tends to that of `L`. -/
lemma tendsto_choi_evolution (L : MatrixMap d d ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • ((evolution L t).choi_matrix - (id d ℂ).choi_matrix))
      (𝓝[>] 0) (𝓝 L.choi_matrix) := by
  let _ : NormedRing (Matrix (d × d) (d × d) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (d × d) (d × d) ℂ) := Matrix.linftyOpNormedAlgebra
  have h := (tendsto_smul_exp_smul_sub_one_sub (toMatrix L)).add_const (toMatrix L)
  rw [zero_add] at h
  have hc := ((LinearMap.continuous_of_finiteDimensional
    (choiOfTransfer (d := d))).tendsto _).comp (h.mono_left (nhdsGT_le_nhdsNE 0))
  rw [choiOfTransfer_apply, LinearEquiv.symm_apply_apply] at hc
  refine hc.congr fun t => ?_
  simp only [Function.comp_apply, sub_add_cancel, ← Complex.coe_smul, map_smul, map_sub]
  simp only [choiOfTransfer_apply, toMatrix_symm_one]
  rfl

/-- **Conditional complete positivity.** If `e^{tL}` is completely positive and trace
preserving for small `t > 0`, then the Choi matrix of `L` is Hermitian, positive on vectors
orthogonal to `Ω`, and `L` is traceless. -/
lemma choi_conditions_of_evolution {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 < t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving) :
    L.choi_matrix.IsHermitian ∧
      (∀ v, star maxEntangled ⬝ᵥ v = 0 → 0 ≤ star v ⬝ᵥ (L.choi_matrix *ᵥ v)) ∧
      ∀ ρ, (L ρ).trace = 0 := by
  have hlim := tendsto_choi_evolution L
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hpsd (t : ℝ) (ht : 0 < t) := (choi_PSD_iff_CP_map _).mp (h t ht).1
  refine ⟨?_, fun v hv => ?_, fun ρ => ?_⟩
  · refine isClosed_setOfPred_isHermitian.mem_of_tendsto hlim (hev.mono fun t ht => ?_)
    have := ((hpsd t ht).1.sub choi_id_is_PSD.1)
    simpa [IsHermitian, conjTranspose_smul] using congrArg (t⁻¹ • ·) this
  · have hq : Continuous fun M : Matrix (d × d) (d × d) ℂ => star v ⬝ᵥ (M *ᵥ v) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine (isClosed_le continuous_const hq).mem_of_tendsto hlim (hev.mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq, smul_mulVec, sub_mulVec, dotProduct_smul,
      dotProduct_sub, choi_matrix_id, vecMulVec_mulVec, op_smul_eq_smul, smul_eq_mul]
    rw [show star v ⬝ᵥ maxEntangled = star (star maxEntangled ⬝ᵥ v) from star_dotProduct _ _,
      hv, star_zero, zero_mul, sub_zero, ← Complex.coe_smul]
    exact smul_nonneg (by positivity) ((hpsd t ht).dotProduct_mulVec_nonneg v)
  · have hcont : Continuous fun M : Matrix (d × d) (d × d) ℂ => (of_choi_matrix M ρ).trace :=
      LinearMap.continuous_of_finiteDimensional ((traceLinearMap d ℂ ℂ) ∘ₗ
        (LinearMap.applyₗ ρ) ∘ₗ (choi_equiv : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap)
    have h0 : (of_choi_matrix L.choi_matrix ρ).trace = 0 := by
      refine (isClosed_eq hcont (continuous_const (y := (0 : ℂ)))).mem_of_tendsto hlim
        (hev.mono fun t ht => ?_)
      simp only [Set.mem_ofPred_eq]
      rw [show t⁻¹ • ((evolution L t).choi_matrix - (id d ℂ).choi_matrix) =
        choi_equiv (t⁻¹ • (evolution L t - id d ℂ)) by
          ext
          simp [choi_matrix]]
      rw [choi_equiv_apply, choi_map_inv]
      simp [trace_smul, (h t ht).2 ρ]
    simpa using h0

/-! ### D.2. Decomposition of the generator -/

/-- The vector with entries `K i j` at `(i, j)`. -/
def vecOfMatrix (K : Matrix d d ℂ) : d × d → ℂ := fun p => K p.1 p.2

lemma choi_matrix_leftRight (K : Matrix d d ℂ) :
    (leftRight K).choi_matrix = vecMulVec (vecOfMatrix K) (star maxEntangled) +
      vecMulVec maxEntangled (star (vecOfMatrix K)) := by
  rw [star_maxEntangled]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [choi_matrix, leftRight_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.single_apply, conjTranspose_apply, vecMulVec_apply, vecOfMatrix, maxEntangled,
    Pi.star_apply]
  simp [ite_and, eq_comm]

lemma dotProduct_maxEntangled :
    star (maxEntangled : d × d → ℂ) ⬝ᵥ maxEntangled = (Fintype.card d : ℂ) := by
  rw [star_maxEntangled]
  simp [dotProduct, maxEntangled, Fintype.sum_prod_type, Finset.sum_ite_eq]

/-- The rank-two correction `a` that removes from the Choi matrix the part along `Ω`. -/
noncomputable def choiCorrection (C : Matrix (d × d) (d × d) ℂ) : d × d → ℂ :=
  ((Fintype.card d : ℂ)⁻¹) • (C *ᵥ maxEntangled) -
    ((2 : ℂ) * (Fintype.card d : ℂ) ^ 2)⁻¹ •
      (star maxEntangled ⬝ᵥ (C *ᵥ maxEntangled)) • maxEntangled

/-- The quadratic form of the corrected Choi matrix equals that of `C` on the projection of
the vector orthogonal to `Ω`. -/
lemma dotProduct_correction {C : Matrix (d × d) (d × d) ℂ} (hC : C.IsHermitian)
    (x : d × d → ℂ) :
    star x ⬝ᵥ ((C - vecMulVec (choiCorrection C) (star maxEntangled) -
      vecMulVec maxEntangled (star (choiCorrection C))) *ᵥ x) =
    star (x - ((Fintype.card d : ℂ)⁻¹ * (star maxEntangled ⬝ᵥ x)) • maxEntangled) ⬝ᵥ
      (C *ᵥ (x - ((Fintype.card d : ℂ)⁻¹ * (star maxEntangled ⬝ᵥ x)) • maxEntangled)) := by
  have hCx (y : d × d → ℂ) : star (C *ᵥ maxEntangled) ⬝ᵥ y = maxEntangled ⬝ᵥ (C *ᵥ y) := by
    rw [star_mulVec, ← dotProduct_mulVec, hC.eq, star_maxEntangled]
  have hc : star (maxEntangled ⬝ᵥ (C *ᵥ maxEntangled)) =
      maxEntangled ⬝ᵥ (C *ᵥ maxEntangled) := by
    rw [← star_dotProduct_star, star_maxEntangled, hCx]
  have hxΩ : star (maxEntangled ⬝ᵥ x) = star x ⬝ᵥ maxEntangled := by
    rw [← star_dotProduct_star, star_maxEntangled]
  simp only [choiCorrection, star_maxEntangled, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_sub, star_smul, sub_dotProduct,
    smul_dotProduct, mulVec_sub, mulVec_smul, star_mul', star_inv₀, star_pow, star_natCast,
    star_ofNat, hc, hCx, hxΩ]
  ring

/-- The Choi matrix with its rank-two part along `Ω` removed. -/
noncomputable def correctedChoi (C : Matrix (d × d) (d × d) ℂ) : Matrix (d × d) (d × d) ℂ :=
  C - vecMulVec (choiCorrection C) (star maxEntangled) -
    vecMulVec maxEntangled (star (choiCorrection C))

/-- A Hermitian matrix positive on `Ω^⊥` becomes positive semidefinite after the correction. -/
lemma posSemidef_correctedChoi {C : Matrix (d × d) (d × d) ℂ} (hC : C.IsHermitian)
    (hc : ∀ v, star maxEntangled ⬝ᵥ v = 0 → 0 ≤ star v ⬝ᵥ (C *ᵥ v)) :
    (correctedChoi C).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · simp only [correctedChoi, IsHermitian, conjTranspose_sub, conjTranspose_vecMulVec,
      star_star, hC.eq]
    abel
  rw [correctedChoi, dotProduct_correction hC]
  apply hc
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [dotProduct]
  have hn : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [dotProduct_sub, dotProduct_smul, dotProduct_maxEntangled, smul_eq_mul]
  field_simp
  ring

/-- **Decomposition.** A generator whose Choi matrix is Hermitian and positive on `Ω^⊥` is a
completely positive part plus a drift. -/
lemma exists_eq_of_kraus_add_leftRight {L : MatrixMap d d ℂ} (hH : L.choi_matrix.IsHermitian)
    (hc : ∀ v, star maxEntangled ⬝ᵥ v = 0 → 0 ≤ star v ⬝ᵥ (L.choi_matrix *ᵥ v)) :
    ∃ (V : d × d → Matrix d d ℂ) (K : Matrix d d ℂ), L = of_kraus V V + leftRight K := by
  obtain ⟨V, hV⟩ := exists_kraus_of_choi_PSD _ (posSemidef_correctedChoi hH hc)
  refine ⟨V, Matrix.of fun i j => choiCorrection L.choi_matrix (i, j), choi_matrix_inj ?_⟩
  have hadd (M N : MatrixMap d d ℂ) : (M + N).choi_matrix = M.choi_matrix + N.choi_matrix := by
    ext
    simp [choi_matrix]
  rw [hadd, ← hV, choi_matrix_leftRight]
  simp only [correctedChoi]
  have hv : vecOfMatrix (Matrix.of fun i j => choiCorrection L.choi_matrix (i, j)) =
      choiCorrection L.choi_matrix := rfl
  rw [hv]
  abel

/-- With trace preservation the drift is fixed by the jump operators up to a Hamiltonian. -/
lemma exists_eq_lindbladian {ι : Type*} [Fintype ι] {V : ι → Matrix d d ℂ}
    {K : Matrix d d ℂ} (h : ∀ ρ, ((of_kraus V V + leftRight K) ρ).trace = 0) :
    ∃ H : Matrix d d ℂ, H.IsHermitian ∧ of_kraus V V + leftRight K = lindbladian H V := by
  set S := ∑ k, (V k)ᴴ * V k
  have hS : Sᴴ = S := by simp [S, conjTranspose_sum, conjTranspose_mul]
  have hK : S + K + Kᴴ = 0 := eq_zero_of_forall_trace_mul_eq_zero fun ρ => by
    rw [← trace_of_kraus_add_leftRight]
    exact h ρ
  have hK' : Kᴴ = -S - K := by
    calc Kᴴ = S + K + Kᴴ - S - K := by abel
      _ = -S - K := by rw [hK]; abel
  refine ⟨Complex.I • (K + (2 : ℂ)⁻¹ • S), ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, hS, hK']
    simp only [Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
    module
  · rw [lindbladian, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    congr 2
    module

/-! ## E. The GKLS theorem -/

/-- Lindblad generators with any finite family of jump operators generate completely positive,
trace-preserving maps for all `t ≥ 0`. -/
lemma lindbladian_evolution {ι : Type*} [Fintype ι] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : ι → Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (evolution (lindbladian H V) t).IsCompletelyPositive ∧
      (evolution (lindbladian H V) t).IsTracePreserving :=
  ⟨isCompletelyPositive_evolution (of_kraus_isCompletelyPositive V) _ ht,
    isTracePreserving_evolution (trace_lindbladian hH V) t⟩

/-- **GKLS theorem** (Gorini–Kossakowski–Sudarshan, Lindblad). A linear map `L` on `d × d`
complex matrices generates completely positive, trace-preserving maps `e^{tL}` for all `t ≥ 0`
if and only if it is of Lindblad form `ρ ↦ -i[H, ρ] + Σ_k (V_k ρ V_kᴴ - ½ {V_kᴴ V_k, ρ})`
with `H` Hermitian. At most `d²` jump operators are needed. -/
theorem gkls (L : MatrixMap d d ℂ) :
    (∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving) ↔
      ∃ (H : Matrix d d ℂ) (V : d × d → Matrix d d ℂ), H.IsHermitian ∧
        L = lindbladian H V := by
  constructor
  · intro h
    obtain ⟨hH, hc, htr⟩ := choi_conditions_of_evolution fun t ht => h t ht.le
    obtain ⟨V, K, rfl⟩ := exists_eq_of_kraus_add_leftRight hH hc
    obtain ⟨H, hH', hL⟩ := exists_eq_lindbladian htr
    exact ⟨H, V, hH', hL⟩
  · rintro ⟨H, V, hH, rfl⟩ t ht
    exact lindbladian_evolution hH V ht

end MatrixMap
