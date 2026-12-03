/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.GKLS
public import PhyslibAlpha.ProbabilisticTheory.WStarAlgebra.RankOnePairing
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Kraus decomposition of completely positive maps on the trace class

A bounded completely positive map `Φ` on the trace class of a Hilbert space of any dimension is
a Kraus sum `Φ ρ = Σⱼ Lⱼ ρ Lⱼ†`, the sum converging in every matrix element.

## i. Overview

The Choi kernel `k((x, a), (y, b)) = ⟪a, Φ(|x⟩⟨y|) b⟫` is a positive definite kernel on `H × H`:
this is complete positivity tested on the positive blocks `(|xᵢ⟩⟨xⱼ|)ᵢⱼ`. Its Kolmogorov
decomposition is built as the completion `K` of the finitely supported sums `Σ x ⊗ a` with the
kernel as semi-inner product. The vector `ι(x, a) ∈ K` of `x ⊗ a` is linear in `a` and
conjugate-linear in `x`, and `‖ι(x, a)‖ ≤ √‖Φ‖ ‖x‖ ‖a‖`.

A Hilbert basis `(fⱼ)` of `K` gives one Kraus operator per basis vector, through
`⟪Lⱼ x, a⟫ = ⟪fⱼ, ι(x, a)⟫`. Parseval's identity in `K` is the Kraus sum on rank-one operators:
`Σⱼ ⟪a, Lⱼ x⟫ ⟪Lⱼ y, b⟫ = ⟪ι(x, a), ι(y, b)⟫ = ⟪a, Φ(|x⟩⟨y|) b⟫`.

For a general trace-class `ρ`, the partial sums `ρ ↦ Σ_{j ∈ s} ⟪a, Lⱼ ρ Lⱼ† b⟫` are uniformly
bounded functionals: each is the trace pairing with `Σ_{j ∈ s} Lⱼ† |b⟩⟨a| Lⱼ`, whose operator norm
is at most `‖Φ‖ ‖a‖ ‖b‖` by Bessel's inequality in `K`. An equicontinuous family converging on the
dense span of rank-one operators converges everywhere.

No representation theory of `B(H)` and no normality argument enters: the trace-class picture is
already the predual one.

In the GKLS theorem the effect `P` of the gain is then `Σⱼ Lⱼ† Lⱼ`: the trace of `J(|x⟩⟨x|)` is the
double sum `Σⱼ Σₖ |⟪eₖ, Lⱼ x⟫|²` over a Hilbert basis `(eₖ)` of `H`, and the order of summation of a
nonnegative double series can be exchanged.

## ii. Key results

- `TraceClass.hasSum_inner_krausOps` : the Kraus sum on rank-one operators.
- `TraceClass.hasSum_inner_kraus_krausOps` : the Kraus sum on every trace-class operator,
  in matrix elements.
- `TraceClass.exists_kraus_of_isCompletelyPositive` : Kraus decomposition of a completely positive
  map, with `‖Lⱼ‖ ≤ √‖Φ‖`.
- `TraceClass.hasSum_norm_sq_kraus` : `Tr J(|x⟩⟨x|) = Σⱼ ‖Lⱼ x‖²` for a Kraus sum `J`.
- `TraceClass.gkls_kraus` : the GKLS theorem with the gain written as a Kraus sum and
  `P = Σⱼ Lⱼ† Lⱼ`.

## iii. Table of contents

- A. The Choi kernel
- B. The Kolmogorov space
- C. Kraus operators
- D. The Kraus sum
- E. The GKLS theorem in Kraus form

## iv. References

- K. Kraus, *General state changes in quantum theory*, Ann. Phys. 64, 311 (1971).
  https://doi.org/10.1016/0003-4916(71)90108-4
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976). https://doi.org/10.1007/BF01608499
-/

@[expose] public noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory.TraceClass

open Filter Set ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The Choi kernel -/

lemma traceClass_add_apply (X Y : TraceClass H) (w : H) : (X + Y).1 w = X.1 w + Y.1 w := rfl

lemma rankOneTraceClass_add_left (x x' y : H) :
    rankOneTraceClass (x + x') y = rankOneTraceClass x y + rankOneTraceClass x' y := by
  apply Subtype.ext
  ext w
  change ⟪y, w⟫_ℂ • (x + x') = ⟪y, w⟫_ℂ • x + ⟪y, w⟫_ℂ • x'
  rw [smul_add]

lemma rankOneTraceClass_smul_left (c : ℂ) (x y : H) :
    rankOneTraceClass (c • x) y = c • rankOneTraceClass x y := by
  apply Subtype.ext
  ext w
  change ⟪y, w⟫_ℂ • (c • x) = c • (⟪y, w⟫_ℂ • x)
  rw [smul_comm]

section Kernel

variable (Φ : TraceClass H →L[ℂ] TraceClass H)

/-- The Choi kernel `⟪a, Φ(|x⟩⟨y|) b⟫` of a map on the trace class. -/
def choiKernel (x a y b : H) : ℂ := ⟪a, (Φ (rankOneTraceClass x y)).1 b⟫_ℂ

lemma choiKernel_add_left (x x' a y b : H) :
    choiKernel Φ (x + x') a y b = choiKernel Φ x a y b + choiKernel Φ x' a y b := by
  simp only [choiKernel, rankOneTraceClass_add_left, map_add, traceClass_add_apply,
    inner_add_right]

lemma choiKernel_smul_left (c : ℂ) (x a y b : H) :
    choiKernel Φ (c • x) a y b = c * choiKernel Φ x a y b := by
  simp only [choiKernel, rankOneTraceClass_smul_left, map_smul, traceClass_smul_apply,
    inner_smul_right]

lemma choiKernel_add_mid (x a a' y b : H) :
    choiKernel Φ x (a + a') y b = choiKernel Φ x a y b + choiKernel Φ x a' y b := by
  simp only [choiKernel, inner_add_left]

lemma choiKernel_smul_mid (c : ℂ) (x a y b : H) :
    choiKernel Φ x (c • a) y b = starRingEnd ℂ c * choiKernel Φ x a y b := by
  simp only [choiKernel, inner_smul_left]

@[simp] lemma choiKernel_zero_mid (x y b : H) : choiKernel Φ x 0 y b = 0 := by
  simp [choiKernel]

@[simp] lemma choiKernel_zero_right (x a y : H) : choiKernel Φ x a y 0 = 0 := by
  simp [choiKernel]

lemma norm_choiKernel_le (x a y b : H) :
    ‖choiKernel Φ x a y b‖ ≤ ‖Φ‖ * ‖x‖ * ‖y‖ * (‖a‖ * ‖b‖) := by
  set T := Φ (rankOneTraceClass x y)
  have hT : ‖T.1‖ ≤ ‖T‖ := opNorm_le_traceNorm T.2
  have hΦ : ‖T‖ ≤ ‖Φ‖ * ‖x‖ * ‖y‖ := by
    rw [mul_assoc]
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rankOneTraceClass_norm_le x y)
      (norm_nonneg _))
  calc ‖choiKernel Φ x a y b‖ ≤ ‖a‖ * (‖T.1‖ * ‖b‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (T.1.le_opNorm b) (norm_nonneg _))
    _ ≤ ‖a‖ * ((‖Φ‖ * ‖x‖ * ‖y‖) * ‖b‖) := by gcongr; exact hT.trans hΦ
    _ = _ := by ring

/-- The Choi kernel extended sesquilinearly to finitely supported sums `Σ x ⊗ a`. -/
def choiInner (c d : H →₀ H) : ℂ :=
  c.sum fun x a => d.sum fun y b => choiKernel Φ x a y b

lemma choiInner_single (x a y b : H) :
    choiInner Φ (Finsupp.single x a) (Finsupp.single y b) = choiKernel Φ x a y b := by
  simp [choiInner, Finsupp.sum_single_index]

lemma choiInner_single_right (c : H →₀ H) (y b : H) :
    choiInner Φ c (Finsupp.single y b) = c.sum fun x a => choiKernel Φ x a y b := by
  simp [choiInner, Finsupp.sum_single_index]

lemma choiInner_eq_sum_right (c d : H →₀ H) :
    choiInner Φ c d = d.sum fun y b => choiInner Φ c (Finsupp.single y b) := by
  simp only [choiInner_single_right]
  exact Finsupp.sum_comm _ _ _

lemma choiInner_add_left (c c' d : H →₀ H) :
    choiInner Φ (c + c') d = choiInner Φ c d + choiInner Φ c' d := by
  unfold choiInner
  rw [Finsupp.sum_add_index']
  · intro x
    simp
  · intro x a a'
    simp only [choiKernel_add_mid]
    exact Finsupp.sum_add

lemma choiInner_smul_left (r : ℂ) (c d : H →₀ H) :
    choiInner Φ (r • c) d = starRingEnd ℂ r * choiInner Φ c d := by
  unfold choiInner
  rw [Finsupp.sum_smul_index']
  · simp only [choiKernel_smul_mid, Finsupp.mul_sum]
  · intro x
    simp

variable {Φ} (hΦ : IsCompletelyPositive Φ)
include hΦ

lemma choiInner_conj_symm (c d : H →₀ H) :
    starRingEnd ℂ (choiInner Φ d c) = choiInner Φ c d := by
  unfold choiInner
  simp only [map_finsuppSum]
  have h (x a y b : H) : starRingEnd ℂ (choiKernel Φ y b x a) = choiKernel Φ x a y b := by
    rw [choiKernel, hΦ.inner_rankOne_swap x y a b, Complex.conj_conj, choiKernel]
  simp only [h]
  exact Finsupp.sum_comm _ _ _

lemma choiInner_self_nonneg (c : H →₀ H) : 0 ≤ choiInner Φ c c := by
  classical
  set s := c.support
  let e := s.equivFin
  let p : Fin s.card → H := fun i => (e.symm i : H)
  have key (F : H → ℂ) : ∑ x ∈ s, F x = ∑ i : Fin s.card, F (p i) := by
    rw [← Finset.sum_coe_sort s]
    exact (e.symm.sum_comp (fun x : s => F x)).symm
  have h := hΦ s.card (fun i j => rankOneTraceClass (p i) (p j)) (blockForm_rankOne_nonneg p)
    (fun i => c (p i))
  convert h using 1
  simp only [choiInner, Finsupp.sum, choiKernel]
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key]

end Kernel

/-! ## B. The Kolmogorov space -/

section Space

variable {Φ : TraceClass H →L[ℂ] TraceClass H} (hΦ : IsCompletelyPositive Φ)

/-- Finitely supported sums `Σ x ⊗ a` carrying the Choi kernel as semi-inner product. -/
def KrausPre (_hΦ : IsCompletelyPositive Φ) := H →₀ H

instance : AddCommGroup (KrausPre hΦ) := inferInstanceAs (AddCommGroup (H →₀ H))

instance : Module ℂ (KrausPre hΦ) := inferInstanceAs (Module ℂ (H →₀ H))

/-- The Choi kernel as a positive semidefinite inner product on finitely supported sums. -/
@[instance_reducible]
def krausCore : PreInnerProductSpace.Core ℂ (KrausPre hΦ) where
  inner c d := choiInner Φ c d
  conj_inner_symm c d := choiInner_conj_symm hΦ c d
  re_inner_nonneg c := (Complex.nonneg_iff.mp (choiInner_self_nonneg hΦ c)).1
  add_left := choiInner_add_left Φ
  smul_left c d r := choiInner_smul_left Φ r c d

instance : SeminormedAddCommGroup (KrausPre hΦ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (KrausPre hΦ) _ _ _ (krausCore hΦ)

instance : InnerProductSpace ℂ (KrausPre hΦ) := InnerProductSpace.ofCore (krausCore hΦ)

/-- The Kolmogorov space of the Choi kernel: the Hilbert space in which the Kraus operators are
read off. -/
abbrev KrausSpace := UniformSpace.Completion (KrausPre hΦ)

/-- A finitely supported sum, seen in the pre-Hilbert space. -/
def toKrausPre (c : H →₀ H) : KrausPre hΦ := c

lemma inner_toKrausPre (c d : H →₀ H) :
    ⟪toKrausPre hΦ c, toKrausPre hΦ d⟫_ℂ = choiInner Φ c d := rfl

lemma toKrausPre_add (c d : H →₀ H) :
    toKrausPre hΦ (c + d) = toKrausPre hΦ c + toKrausPre hΦ d := rfl

lemma toKrausPre_smul (r : ℂ) (c : H →₀ H) : toKrausPre hΦ (r • c) = r • toKrausPre hΦ c := rfl

/-- The vector of `x ⊗ a` in the Kolmogorov space. -/
def choiVec (x a : H) : KrausSpace hΦ :=
  ((toKrausPre hΦ (Finsupp.single x a) : KrausPre hΦ) : KrausSpace hΦ)

lemma inner_choiVec (x a y b : H) :
    ⟪choiVec hΦ x a, choiVec hΦ y b⟫_ℂ = choiKernel Φ x a y b := by
  rw [choiVec, choiVec, UniformSpace.Completion.inner_coe, inner_toKrausPre, choiInner_single]

/-- A pre-Hilbert vector orthogonal to every `x ⊗ a` vanishes in the completion. -/
lemma coe_eq_zero_of_inner_single (p : KrausPre hΦ)
    (h : ∀ y b, ⟪p, toKrausPre hΦ (Finsupp.single y b)⟫_ℂ = 0) :
    (p : KrausSpace hΦ) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : H →₀ H, toKrausPre hΦ c = p := ⟨p, rfl⟩
  simp only [inner_toKrausPre] at h
  have h0 : ⟪toKrausPre hΦ c, toKrausPre hΦ c⟫_ℂ = 0 := by
    rw [inner_toKrausPre, choiInner_eq_sum_right]
    simp only [Finsupp.sum]
    exact Finset.sum_eq_zero fun y _ => h y _
  rw [← norm_eq_zero, UniformSpace.Completion.norm_coe]
  have hsq : ‖toKrausPre hΦ c‖ ^ 2 = 0 := by
    rw [@norm_sq_eq_re_inner ℂ, h0]
    simp
  exact pow_eq_zero_iff two_ne_zero |>.mp hsq

lemma choiVec_add_left (x x' a : H) :
    choiVec hΦ (x + x') a = choiVec hΦ x a + choiVec hΦ x' a := by
  rw [← sub_eq_zero, choiVec, choiVec, choiVec, ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_sub]
  refine coe_eq_zero_of_inner_single hΦ _ fun y b => ?_
  rw [inner_sub_left, inner_add_left, inner_toKrausPre, inner_toKrausPre, inner_toKrausPre,
    choiInner_single, choiInner_single, choiInner_single, choiKernel_add_left, sub_self]

lemma choiVec_smul_left (c : ℂ) (x a : H) :
    choiVec hΦ (c • x) a = starRingEnd ℂ c • choiVec hΦ x a := by
  rw [← sub_eq_zero, choiVec, choiVec, ← UniformSpace.Completion.coe_smul,
    ← UniformSpace.Completion.coe_sub]
  refine coe_eq_zero_of_inner_single hΦ _ fun y b => ?_
  rw [inner_sub_left, inner_smul_left, inner_toKrausPre, inner_toKrausPre, choiInner_single,
    choiInner_single, choiKernel_smul_left, Complex.conj_conj, sub_self]

lemma choiVec_add_right (x a a' : H) :
    choiVec hΦ x (a + a') = choiVec hΦ x a + choiVec hΦ x a' := by
  rw [choiVec, choiVec, choiVec, Finsupp.single_add, toKrausPre_add,
    UniformSpace.Completion.coe_add]

lemma choiVec_smul_right (c : ℂ) (x a : H) :
    choiVec hΦ x (c • a) = c • choiVec hΦ x a := by
  rw [choiVec, choiVec, ← Finsupp.smul_single, toKrausPre_smul,
    UniformSpace.Completion.coe_smul]

lemma norm_choiVec_le (x a : H) : ‖choiVec hΦ x a‖ ≤ √‖Φ‖ * ‖x‖ * ‖a‖ := by
  have hsq : ‖choiVec hΦ x a‖ ^ 2 ≤ (√‖Φ‖ * ‖x‖ * ‖a‖) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_choiVec]
    calc RCLike.re (choiKernel Φ x a x a) ≤ ‖choiKernel Φ x a x a‖ := RCLike.re_le_norm _
      _ ≤ ‖Φ‖ * ‖x‖ * ‖x‖ * (‖a‖ * ‖a‖) := norm_choiKernel_le Φ x a x a
      _ = (√‖Φ‖ * ‖x‖ * ‖a‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Space

/-! ## C. Kraus operators -/

section Operators

variable {Φ : TraceClass H →L[ℂ] TraceClass H} (hΦ : IsCompletelyPositive Φ)

/-- The bounded sesquilinear form `(x, a) ↦ ⟪f, ι(x, a)⟫` attached to a vector of the Kolmogorov
space. -/
def krausForm (f : KrausSpace hΦ) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x a => ⟪f, choiVec hΦ x a⟫_ℂ)
      (fun x x' a => by rw [choiVec_add_left, inner_add_right])
      (fun c x a => by rw [choiVec_smul_left, inner_smul_right, smul_eq_mul])
      (fun x a a' => by rw [choiVec_add_right, inner_add_right])
      (fun c x a => by rw [choiVec_smul_right, inner_smul_right, smul_eq_mul]; rfl))
    (‖f‖ * √‖Φ‖) fun x a => by
      change ‖⟪f, choiVec hΦ x a⟫_ℂ‖ ≤ _
      calc ‖⟪f, choiVec hΦ x a⟫_ℂ‖ ≤ ‖f‖ * ‖choiVec hΦ x a‖ := norm_inner_le_norm _ _
        _ ≤ ‖f‖ * (√‖Φ‖ * ‖x‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left (norm_choiVec_le hΦ x a) (norm_nonneg _)
        _ = _ := by ring

lemma krausForm_apply (f : KrausSpace hΦ) (x a : H) :
    krausForm hΦ f x a = ⟪f, choiVec hΦ x a⟫_ℂ := rfl

/-- The Kraus operator attached to a vector `f` of the Kolmogorov space:
`⟪L x, a⟫ = ⟪f, ι(x, a)⟫`. -/
def krausOp (f : KrausSpace hΦ) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (krausForm hΦ f)

lemma inner_krausOp_left (f : KrausSpace hΦ) (x a : H) :
    ⟪krausOp hΦ f x, a⟫_ℂ = ⟪f, choiVec hΦ x a⟫_ℂ :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _

lemma inner_krausOp_right (f : KrausSpace hΦ) (x a : H) :
    ⟪a, krausOp hΦ f x⟫_ℂ = ⟪choiVec hΦ x a, f⟫_ℂ := by
  rw [← inner_conj_symm, inner_krausOp_left, inner_conj_symm]

lemma norm_krausOp_le (f : KrausSpace hΦ) : ‖krausOp hΦ f‖ ≤ ‖f‖ * √‖Φ‖ := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  set y := krausOp hΦ f x
  have h : ‖y‖ * ‖y‖ ≤ ‖y‖ * (‖f‖ * √‖Φ‖ * ‖x‖) := by
    rw [← @inner_self_eq_norm_mul_norm ℂ]
    calc RCLike.re ⟪y, y⟫_ℂ ≤ ‖⟪y, y⟫_ℂ‖ := RCLike.re_le_norm _
      _ = ‖⟪f, choiVec hΦ x y⟫_ℂ‖ := by rw [inner_krausOp_left]
      _ ≤ ‖f‖ * ‖choiVec hΦ x y‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (√‖Φ‖ * ‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_choiVec_le hΦ x y) (norm_nonneg _)
      _ = _ := by ring
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · rw [← hy]
    positivity
  · exact le_of_mul_le_mul_left h hy

/-- The index set of the Kraus family: a Hilbert basis of the Kolmogorov space. -/
def KrausIndex : Set (KrausSpace hΦ) := (exists_hilbertBasis ℂ (KrausSpace hΦ)).choose

/-- A Hilbert basis of the Kolmogorov space. -/
def krausBasis : HilbertBasis (KrausIndex hΦ) ℂ (KrausSpace hΦ) :=
  (exists_hilbertBasis ℂ (KrausSpace hΦ)).choose_spec.choose

/-- The Kraus operators of a completely positive map, one for each basis vector of its
Kolmogorov space. -/
def krausOps (j : KrausIndex hΦ) : H →L[ℂ] H := krausOp hΦ (krausBasis hΦ j)

lemma norm_krausOps_le (j : KrausIndex hΦ) : ‖krausOps hΦ j‖ ≤ √‖Φ‖ := by
  refine (norm_krausOp_le hΦ (krausBasis hΦ j)).trans (le_of_eq ?_)
  rw [(krausBasis hΦ).orthonormal.1 j, one_mul]

end Operators

/-! ## D. The Kraus sum -/

section Sum

variable {Φ : TraceClass H →L[ℂ] TraceClass H} (hΦ : IsCompletelyPositive Φ)

/-- **The Kraus sum on rank-one operators.** `Σⱼ ⟪a, Lⱼ x⟫ ⟪Lⱼ y, b⟫ = ⟪a, Φ(|x⟩⟨y|) b⟫`. -/
theorem hasSum_inner_krausOps (x a y b : H) :
    HasSum (fun j => ⟪a, krausOps hΦ j x⟫_ℂ * ⟪krausOps hΦ j y, b⟫_ℂ)
      ⟪a, (Φ (rankOneTraceClass x y)).1 b⟫_ℂ := by
  simp only [krausOps, inner_krausOp_right, inner_krausOp_left]
  rw [← choiKernel, ← inner_choiVec]
  exact (krausBasis hΦ).hasSum_inner_mul_inner _ _

lemma inner_kraus_rankOne (A : H →L[ℂ] H) (x y a b : H) :
    ⟪a, (kraus A (rankOneTraceClass x y)).1 b⟫_ℂ = ⟪a, A x⟫_ℂ * ⟪A y, b⟫_ℂ := by
  rw [kraus_rankOne, rankOneTraceClass_apply, inner_smul_right, mul_comm]

/-- Bessel's inequality for the bilinear sums `Σ_{i ∈ s} ⟪z, fᵢ⟫ ⟪fᵢ, w⟫`. -/
lemma norm_sum_inner_mul_inner_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ι → E} (hf : Orthonormal ℂ f) (s : Finset ι) (z w : E) :
    ‖∑ i ∈ s, ⟪z, f i⟫_ℂ * ⟪f i, w⟫_ℂ‖ ≤ ‖z‖ * ‖w‖ := by
  calc ‖∑ i ∈ s, ⟪z, f i⟫_ℂ * ⟪f i, w⟫_ℂ‖ ≤ ∑ i ∈ s, ‖⟪f i, z⟫_ℂ‖ * ‖⟪f i, w⟫_ℂ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_mul, norm_inner_symm]
    _ ≤ √(∑ i ∈ s, ‖⟪f i, z⟫_ℂ‖ ^ 2) * √(∑ i ∈ s, ‖⟪f i, w⟫_ℂ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(‖z‖ ^ 2) * √(‖w‖ ^ 2) := by
        gcongr
        · exact Orthonormal.sum_inner_products_le z hf
        · exact Orthonormal.sum_inner_products_le w hf
    _ = ‖z‖ * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The finite partial Kraus sums tested against `|b⟩⟨a|` are uniformly bounded functionals. -/
lemma norm_sum_inner_kraus_le (s : Finset (KrausIndex hΦ)) (a b : H) (T : TraceClass H) :
    ‖∑ j ∈ s, ⟪a, (kraus (krausOps hΦ j) T).1 b⟫_ℂ‖ ≤ ‖Φ‖ * ‖a‖ * ‖b‖ * ‖T‖ := by
  set X : H →L[ℂ] H :=
    ∑ j ∈ s, star (krausOps hΦ j) * InnerProductSpace.rankOne ℂ b a * krausOps hΦ j
  have hX : ∑ j ∈ s, ⟪a, (kraus (krausOps hΦ j) T).1 b⟫_ℂ = tracePairing X T := by
    have h (j : KrausIndex hΦ) : ⟪a, (kraus (krausOps hΦ j) T).1 b⟫_ℂ =
        tracePairing (star (krausOps hΦ j) * InnerProductSpace.rankOne ℂ b a * krausOps hΦ j)
          T := by
      rw [← tracePairing_kraus, tracePairing_rankOne_left]
    simp only [h]
    change _ = tracePairingLinear X T
    rw [map_sum]
    exact (sum_apply _ _ _).symm
  have hinner (u v : H) : ⟪u, X v⟫_ℂ = ∑ j ∈ s,
      ⟪choiVec hΦ v a, krausBasis hΦ j⟫_ℂ * ⟪krausBasis hΦ j, choiVec hΦ u b⟫_ℂ := by
    simp only [X, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪u, star (krausOps hΦ j) (InnerProductSpace.rankOne ℂ b a (krausOps hΦ j v))⟫_ℂ = _
    rw [star_eq_adjoint, adjoint_inner_right, InnerProductSpace.rankOne_apply, inner_smul_right,
      krausOps, inner_krausOp_right, inner_krausOp_left]
  have hXn : ‖X‖ ≤ ‖Φ‖ * ‖a‖ * ‖b‖ := by
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    set y := X v
    have h : ‖y‖ * ‖y‖ ≤ ‖y‖ * (‖Φ‖ * ‖a‖ * ‖b‖ * ‖v‖) := by
      rw [← @inner_self_eq_norm_mul_norm ℂ]
      calc RCLike.re ⟪y, y⟫_ℂ ≤ ‖⟪y, X v⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖choiVec hΦ v a‖ * ‖choiVec hΦ y b‖ := by
          rw [hinner]
          exact norm_sum_inner_mul_inner_le (krausBasis hΦ).orthonormal s _ _
        _ ≤ (√‖Φ‖ * ‖v‖ * ‖a‖) * (√‖Φ‖ * ‖y‖ * ‖b‖) := by
          gcongr
          · exact norm_choiVec_le hΦ v a
          · exact norm_choiVec_le hΦ y b
        _ = ‖y‖ * (‖Φ‖ * ‖a‖ * ‖b‖ * ‖v‖) := by
          have := Real.mul_self_sqrt (norm_nonneg Φ)
          linear_combination (‖v‖ * ‖a‖ * ‖y‖ * ‖b‖) * this
    rcases (norm_nonneg y).eq_or_lt with hy | hy
    · rw [← hy]
      positivity
    · exact le_of_mul_le_mul_left h hy
  rw [hX]
  calc ‖tracePairing X T‖ ≤ ‖tracePairing X‖ * ‖T‖ := le_opNorm _ _
    _ ≤ ‖X‖ * ‖T‖ := by gcongr; exact norm_tracePairing_le X
    _ ≤ ‖Φ‖ * ‖a‖ * ‖b‖ * ‖T‖ := by gcongr

/-- **The Kraus sum.** Every completely positive map on the trace class is
`Φ ρ = Σⱼ Lⱼ ρ Lⱼ†`, the sum converging in every matrix element. -/
theorem hasSum_inner_kraus_krausOps (T : TraceClass H) (a b : H) :
    HasSum (fun j => ⟪a, (kraus (krausOps hΦ j) T).1 b⟫_ℂ) ⟪a, (Φ T).1 b⟫_ℂ := by
  set F : Finset (KrausIndex hΦ) → TraceClass H → ℂ :=
    fun s T => ∑ j ∈ s, ⟪a, (kraus (krausOps hΦ j) T).1 b⟫_ℂ
  set G : TraceClass H → ℂ := fun T => ⟪a, (Φ T).1 b⟫_ℂ
  have hFsub (s : Finset (KrausIndex hΦ)) (T T' : TraceClass H) :
      F s T - F s T' = F s (T - T') := by
    simp only [F, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, ← inner_sub_right]
    rfl
  have hF : Equicontinuous F := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => ‖Φ‖ * ‖a‖ * ‖b‖ * r) ?_ F ?_
    · have hc : Continuous fun r : ℝ => ‖Φ‖ * ‖a‖ * ‖b‖ * r := by fun_prop
      simpa using hc.tendsto' 0 0 (by simp)
    · intro T T' s
      rw [dist_eq_norm, dist_eq_norm, hFsub]
      exact norm_sum_inner_kraus_le hΦ s a b _
  have hG : Continuous G := by
    convert ((innerSL ℂ a).comp
      ((ContinuousLinearMap.apply ℂ H b).comp (operatorMap.comp Φ))).continuous using 1
    funext T
    simp [G, operatorMap_apply]
  have hclosed := hF.isClosed_setOfPred_tendsto (l := atTop) hG
  have hspan : ((rankOneSpan (H := H) : Submodule ℂ (TraceClass H)) : Set (TraceClass H)) ⊆
      {T | Tendsto (F · T) atTop (𝓝 (G T))} := by
    intro T hT
    change T ∈ Submodule.span ℂ _ at hT
    induction hT using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨x, y, h⟩ := hS
      have he : S = rankOneTraceClass x y := Subtype.ext h
      subst he
      have := hasSum_inner_krausOps hΦ x a y b
      simp only [← inner_kraus_rankOne] at this
      exact this
    | zero =>
      simp only [mem_ofPred_eq, F, G, map_zero]
      exact tendsto_const_nhds.congr fun s => by simp [show (0 : TraceClass H).1 = 0 from rfl]
    | add T T' _ _ hT hT' =>
      simp only [mem_ofPred_eq, F, G, map_add, traceClass_add_apply, inner_add_right,
        Finset.sum_add_distrib] at hT hT' ⊢
      exact hT.add hT'
    | smul c T _ hT =>
      simp only [mem_ofPred_eq, F, G, map_smul, traceClass_smul_apply, inner_smul_right,
        ← Finset.mul_sum] at hT ⊢
      exact hT.const_mul c
  have hall : closure ((rankOneSpan (H := H) : Submodule ℂ (TraceClass H)) : Set (TraceClass H)) ⊆
      {T | Tendsto (F · T) atTop (𝓝 (G T))} := closure_minimal hspan hclosed
  rw [rankOneSpan_dense.closure_eq] at hall
  exact hall (mem_univ T)

/-- **Kraus decomposition.** A completely positive map on the trace class of a Hilbert space of
any dimension is a Kraus sum `Φ ρ = Σⱼ Lⱼ ρ Lⱼ†`, convergent in every matrix element, with
`‖Lⱼ‖ ≤ √‖Φ‖`. -/
theorem exists_kraus_of_isCompletelyPositive {Φ : TraceClass H →L[ℂ] TraceClass H}
    (hΦ : IsCompletelyPositive Φ) :
    ∃ (ι : Type u) (L : ι → H →L[ℂ] H), (∀ j, ‖L j‖ ≤ √‖Φ‖) ∧
      ∀ (T : TraceClass H) (a b : H),
        HasSum (fun j => ⟪a, (kraus (L j) T).1 b⟫_ℂ) ⟪a, (Φ T).1 b⟫_ℂ :=
  ⟨KrausIndex hΦ, krausOps hΦ, norm_krausOps_le hΦ, hasSum_inner_kraus_krausOps hΦ⟩

end Sum

/-! ## E. The GKLS theorem in Kraus form -/

section GKLS

variable {J : TraceClass H →L[ℂ] TraceClass H} {ι : Type*} {K : ι → H →L[ℂ] H}

/-- A Kraus sum convergent in matrix elements is completely positive. -/
lemma isCompletelyPositive_of_hasSum_kraus
    (hK : ∀ T a b, HasSum (fun j => ⟪a, (kraus (K j) T).1 b⟫_ℂ) ⟪a, (J T).1 b⟫_ℂ) :
    IsCompletelyPositive J := by
  intro n T hT v
  have hs : HasSum (fun j => ∑ i, ∑ l, ⟪v i, (kraus (K j) (T i l)).1 (v l)⟫_ℂ)
      (∑ i, ∑ l, ⟪v i, (J (T i l)).1 (v l)⟫_ℂ) :=
    hasSum_sum fun i _ => hasSum_sum fun l _ => hK _ _ _
  exact hs.nonneg fun j => isCompletelyPositive_kraus (K j) n T hT v

omit [CompleteSpace H] in
lemma inner_mul_inner_conj_eq (z w : H) :
    ⟪z, w⟫_ℂ * ⟪w, z⟫_ℂ = ((‖⟪z, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm w z, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A nonnegative series whose `ℝ≥0∞`-valued sum is `ofReal t` sums to `t`. -/
lemma hasSum_of_tsum_ofReal_eq {α : Type*} {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ}
    (ht : 0 ≤ t) (h : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal t) : HasSum f t := by
  have hs : Summable f := by
    refine summable_of_sum_le (c := t) hf fun u => ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ht, ENNReal.ofReal_sum_of_nonneg fun i _ => hf i, ← h]
    exact sum_le_tsum u
  have he : ∑' i, f i = t := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) ht, ENNReal.ofReal_tsum_of_nonneg hf hs, h]
  exact he ▸ hs.hasSum

/-- **The trace of a Kraus sum.** `Tr J(|x⟩⟨x|) = Σⱼ ‖Lⱼ x‖²`, which is real. -/
lemma hasSum_norm_sq_kraus
    (hK : ∀ T a b, HasSum (fun j => ⟪a, (kraus (K j) T).1 b⟫_ℂ) ⟪a, (J T).1 b⟫_ℂ) (x : H) :
    ∃ t : ℝ, tracePairing 1 (J (rankOneTraceClass x x)) = t ∧
      HasSum (fun j => ‖K j x‖ ^ 2) t := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ H
  set S := J (rankOneTraceClass x x)
  set r : w → ℝ := fun k => (⟪e k, S.1 (e k)⟫_ℂ).re
  have hdiag (k : w) : HasSum (fun j => ‖⟪e k, K j x⟫_ℂ‖ ^ 2) (r k) ∧
      ⟪e k, S.1 (e k)⟫_ℂ = r k := by
    have h := hK (rankOneTraceClass x x) (e k) (e k)
    simp only [inner_kraus_rankOne, inner_mul_inner_conj_eq] at h
    have hr : HasSum (fun j => ‖⟪e k, K j x⟫_ℂ‖ ^ 2) (r k) := by
      have := h.mapL Complex.reCLM
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
      exact this
    exact ⟨hr, h.unique (Complex.hasSum_ofReal.mpr hr)⟩
  have hrow (j : ι) : HasSum (fun k => ‖⟪e k, K j x⟫_ℂ‖ ^ 2) (‖K j x‖ ^ 2) := by
    have h := e.hasSum_inner_mul_inner (K j x) (K j x)
    have h' : HasSum (fun k => ((‖⟪K j x, e k⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((‖K j x‖ ^ 2 : ℝ) : ℂ) := by
      convert h using 1
      · funext k
        exact (inner_mul_inner_conj_eq _ _).symm
      · rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
    simpa only [norm_inner_symm] using Complex.hasSum_ofReal.mp h'
  have htr : HasSum (fun k => ⟪e k, S.1 (e k)⟫_ℂ) (tracePairing 1 S) := by
    rw [tracePairing_one_eq_trace, trace_eq_of_hilbertBasis S.2 e]
    exact (summable_trace_diagonal_of_isTraceClass S.2 e).hasSum
  set t := (tracePairing 1 S).re
  have hreal : HasSum r t := by
    have := htr.mapL Complex.reCLM
    simp only [Complex.reCLM_apply] at this
    exact this
  have hr0 (k : w) : 0 ≤ r k := (hdiag k).1.nonneg fun _ => by positivity
  have htr' : tracePairing 1 S = t := by
    refine htr.unique ?_
    simpa only [(hdiag _).2] using Complex.hasSum_ofReal.mpr hreal
  refine ⟨t, htr', hasSum_of_tsum_ofReal_eq (fun _ => sq_nonneg _) (hreal.nonneg hr0) ?_⟩
  calc ∑' j, ENNReal.ofReal (‖K j x‖ ^ 2)
      = ∑' j, ∑' k, ENNReal.ofReal (‖⟪e k, K j x⟫_ℂ‖ ^ 2) := by
        congr 1
        funext j
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hrow j).summable,
          (hrow j).tsum_eq]
    _ = ∑' k, ∑' j, ENNReal.ofReal (‖⟪e k, K j x⟫_ℂ‖ ^ 2) := tsum_comm
    _ = ∑' k, ENNReal.ofReal (r k) := by
        congr 1
        funext k
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hdiag k).1.summable,
          (hdiag k).1.tsum_eq]
    _ = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hr0 hreal.summable, hreal.tsum_eq]

/-- The trace identity in operator form: `Σⱼ ⟪Lⱼ x, Lⱼ x⟫ = Tr J(|x⟩⟨x|)`. -/
lemma hasSum_inner_self_kraus
    (hK : ∀ T a b, HasSum (fun j => ⟪a, (kraus (K j) T).1 b⟫_ℂ) ⟪a, (J T).1 b⟫_ℂ) (x : H) :
    HasSum (fun j => ⟪K j x, K j x⟫_ℂ) (tracePairing 1 (J (rankOneTraceClass x x))) := by
  obtain ⟨t, ht, hs⟩ := hasSum_norm_sq_kraus hK x
  have he (j : ι) : ⟪K j x, K j x⟫_ℂ = ((‖K j x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [ht]
  simpa only [he] using Complex.hasSum_ofReal.mpr hs

lemma masterPerturbation_eq_add (H₀ P : H →L[ℂ] H) (J : TraceClass H →L[ℂ] TraceClass H) :
    masterPerturbation H₀ P J = masterPerturbation H₀ P 0 + J := by
  simp only [masterPerturbation]
  abel

/-- **The GKLS theorem in Kraus form.** A bounded operator `L` on the trace class of a Hilbert
space of any dimension generates completely positive, trace-preserving maps `e^{tL}` for all
`t ≥ 0` if and only if
`L ρ = -i[H₀, ρ] + Σⱼ Lⱼ ρ Lⱼ† - ½ {P, ρ}` with `H₀`, `P` self-adjoint and `P = Σⱼ Lⱼ† Lⱼ`.
The Kraus sum converges in every matrix element, and `P = Σⱼ Lⱼ† Lⱼ` holds in the quadratic
form, which determines `P`. Here `masterPerturbation H₀ P 0` is `ρ ↦ -i[H₀, ρ] - ½ {P, ρ}`. -/
theorem gkls_kraus (L : TraceClass H →L[ℂ] TraceClass H) :
    (∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (NormedSpace.exp (t • L)) ∧
        ∀ T, tracePairing 1 (NormedSpace.exp (t • L) T) = tracePairing 1 T) ↔
      ∃ (H₀ P : H →L[ℂ] H) (ι : Type u) (K : ι → H →L[ℂ] H),
        IsSelfAdjoint H₀ ∧ IsSelfAdjoint P ∧
          (∀ x, HasSum (fun j => ⟪K j x, K j x⟫_ℂ) ⟪x, P x⟫_ℂ) ∧
          ∀ T a b, HasSum (fun j => ⟪a, (kraus (K j) T).1 b⟫_ℂ)
            (⟪a, (L T).1 b⟫_ℂ - ⟪a, (masterPerturbation H₀ P 0 T).1 b⟫_ℂ) := by
  have hrank (A : H →L[ℂ] H) (x : H) : tracePairing A (rankOneTraceClass x x) = ⟪x, A x⟫_ℂ := by
    rw [rankOneTraceClass, tracePairing_rankOne]
  constructor
  · intro h
    obtain ⟨H₀, P, J, hH, hP, hJ, hTP, rfl⟩ := (gkls L).mp h
    have hK := hasSum_inner_kraus_krausOps hJ
    refine ⟨H₀, P, KrausIndex hJ, krausOps hJ, hH, hP, fun x => ?_, fun T a b => ?_⟩
    · rw [← hrank, ← hTP]
      exact hasSum_inner_self_kraus hK x
    · rw [masterPerturbation_eq_add H₀ P J, add_apply, traceClass_add_apply, inner_add_right,
        add_sub_cancel_left]
      exact hK T a b
  · rintro ⟨H₀, P, ι, K, hH, hP, hPK, hK⟩
    set M := masterPerturbation H₀ P 0
    set J := L - M
    have hJK : ∀ T a b, HasSum (fun j => ⟪a, (kraus (K j) T).1 b⟫_ℂ) ⟪a, (J T).1 b⟫_ℂ := by
      intro T a b
      have h : ⟪a, (J T).1 b⟫_ℂ = ⟪a, (L T).1 b⟫_ℂ - ⟪a, (M T).1 b⟫_ℂ := by
        rw [← inner_sub_right]
        rfl
      rw [h]
      exact hK T a b
    have hJ := isCompletelyPositive_of_hasSum_kraus hJK
    have hL : L = masterPerturbation H₀ P J := by
      rw [masterPerturbation_eq_add]
      simp only [J, M, add_sub_cancel]
    obtain ⟨Q, hQ⟩ := tracePairing_surjective_concrete ((tracePairing 1).comp J)
    have hQ' (T : TraceClass H) : tracePairing Q T = tracePairing 1 (J T) :=
      congrArg (fun f : TraceClass H →L[ℂ] ℂ => f T) hQ
    have hQP : Q = P := by
      have h0 : (Q - P).toLinearMap = 0 := by
        refine (inner_map_self_eq_zero _).mp fun x => ?_
        have hQx : ⟪x, Q x⟫_ℂ = ⟪x, P x⟫_ℂ := by
          rw [← hrank, hQ']
          exact (hasSum_inner_self_kraus hJK x).unique (hPK x)
        rw [← inner_conj_symm]
        simp [inner_sub_right, hQx]
      ext x
      simpa [sub_eq_zero] using LinearMap.congr_fun h0 x
    refine (gkls L).mpr ⟨H₀, P, J, hH, hP, hJ, fun T => ?_, hL⟩
    rw [← hQ', hQP]

end GKLS

end PhyslibAlpha.ProbabilisticTheory.TraceClass
