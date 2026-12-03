/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Time-ordered integrals of pairings and chains

Bounds on integrals over the time-ordered simplex `0 < s_0 < ⋯ < s_{m-1} < t` of products of a
two-point function over pairings of the times, used for the weak-coupling limit of a quasi-free
bath (`QuantumInfo.Channels.QuasiFreeWeakCoupling`).

## i. Overview

- **Simplex integrals.** An integral over the simplex of dimension `m + 1` is an iterated integral
  over the last time and the simplex of dimension `m` below it. Relabeling the times by the
  permutations maps the simplex onto disjoint pieces of the cube `(0, t)^m`.
- **The hafnian majorant.** For an even, nonnegative, integrable two-point bound `b`, the sum over
  all pairings of `2n` times of the products of `b` is the average over permutations
  `hafBound b n s = (2ⁿ n!)⁻¹ Σ_σ Π_k b(s_{σ(2k)} - s_{σ(2k+1)})`. Its integral over the simplex
  is at most `(t B)^n / n!` with `B = ∫_0^∞ b`: the relabelings fill the cube, where the integral
  factorizes over the pairs, each pair contributing at most `2 t B`.
- **Chains.** For a two-time kernel `k` with values in a Banach algebra, the chain series
  `C_{n+1}(t) = ∫_0^t ∫_0^r k(r, q) C_n(q) dq dr` is the simplex integral of the ordered product of
  `k` over consecutive pairs of times. A kernel bounded by `b(r - q)` has a chain bounded by the
  scalar chain of `b`.
- **Scalar chains.** The chain of `b(r - q)` lies between `B_L^n (t - n L)^n / n!` and
  `(t B)^n / n!`, with `B_L = ∫_0^L b`. The lower bound keeps each pair within distance `L`.

## ii. Key results

- `TimeOrdered.setIntegral_simplex_succ` : the simplex integral as an iterated integral.
- `TimeOrdered.setIntegral_simplex_hafBound_le` : the integral of the hafnian majorant.
- `TimeOrdered.chainSeries_eq_setIntegral` : the chain series as a simplex integral.
- `TimeOrdered.norm_chainSeries_le` : the chain of a dominated kernel.
- `TimeOrdered.chainSeries_sub_le` : the upper bound on the scalar chain.
- `TimeOrdered.le_chainSeries_sub` : the lower bound on the scalar chain.

## iii. Table of contents

- A. Integrals over the time-ordered simplex
- B. The hafnian majorant
- C. Chains of two-time kernels
- D. The chain of a scalar two-point bound

## iv. References

- E. B. Davies, *Markovian master equations*, Commun. Math. Phys. 39, 91 (1974).
  https://doi.org/10.1007/BF01608389
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace TimeOrdered

/-! ## A. Integrals over the time-ordered simplex -/

/-- The open time-ordered simplex `0 < s₀ < s₁ < ⋯ < s_{m-1} < t`. -/
def simplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {s | (∀ i, 0 < s i ∧ s i < t) ∧ StrictMono s}

/-- The open cube `(0, t)^m`. -/
def cube (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) := Set.pi univ fun _ => Ioo 0 t

lemma measurableSet_strictMono (m : ℕ) : MeasurableSet {s : Fin m → ℝ | StrictMono s} := by
  have h : {s : Fin m → ℝ | StrictMono s} =
      ⋂ i, ⋂ j, ({_s | ¬ i < j} ∪ {s : Fin m → ℝ | s i < s j}) := by
    ext s
    simp only [mem_iInter, mem_union, StrictMono]
    simp only [mem_ofPred_eq]
    exact forall₂_congr fun i j => imp_iff_not_or
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (MeasurableSet.const _).union (measurableSet_lt (measurable_pi_apply i)
      (measurable_pi_apply j))

lemma measurableSet_simplex (m : ℕ) (t : ℝ) : MeasurableSet (simplex m t) := by
  rw [simplex, ofPred_and]
  refine MeasurableSet.inter ?_ (measurableSet_strictMono m)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

lemma measurableSet_cube (m : ℕ) (t : ℝ) : MeasurableSet (cube m t) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma simplex_subset_cube {m : ℕ} {t r : ℝ} (h : r ≤ t) : simplex m r ⊆ cube m t :=
  fun _ hs i _ => ⟨(hs.1 i).1, (hs.1 i).2.trans_le h⟩

lemma isCompact_closedCube (m : ℕ) (t : ℝ) :
    IsCompact (Set.pi univ fun _ : Fin m => Icc (0 : ℝ) t) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma cube_subset_closedCube (m : ℕ) (t : ℝ) :
    cube m t ⊆ Set.pi univ fun _ : Fin m => Icc (0 : ℝ) t :=
  fun _ hs i _ => Ioo_subset_Icc_self (hs i trivial)

/-- A continuous function is integrable on the cube. -/
lemma integrableOn_cube {X : Type*} [NormedAddCommGroup X] {m : ℕ} {F : (Fin m → ℝ) → X}
    (hF : Continuous F) (t : ℝ) : IntegrableOn F (cube m t) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedCube m t)).mono_set
    (cube_subset_closedCube m t)

lemma integrableOn_simplex {X : Type*} [NormedAddCommGroup X] {m : ℕ} {F : (Fin m → ℝ) → X}
    (hF : Continuous F) (t : ℝ) : IntegrableOn F (simplex m t) :=
  (integrableOn_cube hF t).mono_set (simplex_subset_cube le_rfl)

/-- Appending a last time `r` to a point of the simplex below `r`. -/
lemma snoc_mem_simplex {m : ℕ} {t r : ℝ} {s : Fin m → ℝ} :
    (Fin.snoc s r : Fin (m + 1) → ℝ) ∈ simplex (m + 1) t ↔
      (0 < r ∧ r < t) ∧ s ∈ simplex m r := by
  constructor
  · rintro ⟨hb, hm⟩
    have hr := hb (Fin.last m)
    simp only [Fin.snoc_last] at hr
    refine ⟨hr, fun i => ?_, fun i j hij => ?_⟩
    · have h1 := hb (Fin.castSucc i)
      have h2 := hm (Fin.castSucc_lt_last i)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
      exact ⟨h1.1, h2⟩
    · have := hm (Fin.castSucc_lt_castSucc_iff.2 hij)
      simpa only [Fin.snoc_castSucc] using this
  · rintro ⟨hr, hb, hm⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hr
      | cast i => simpa using ⟨(hb i).1, (hb i).2.trans hr.2⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i => simpa using (hb i).2
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i => simpa using hm (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- **Splitting off the latest time.** The integral over the `(m + 1)`-simplex is the integral
over the latest time `r ∈ (0, t)` of the integral over the `m`-simplex below `r`. -/
lemma setIntegral_simplex_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {F : (Fin (m + 1) → ℝ) → X} (hF : Continuous F) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ s in simplex (m + 1) t, F s =
      ∫ r in (0 : ℝ)..t, ∫ s in simplex m r, F (Fin.snoc s r) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) (Fin.last m)
  have hsymm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.snoc p.2 p.1 := fun p => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  set T : Set (ℝ × (Fin m → ℝ)) := {p | (0 < p.1 ∧ p.1 < t) ∧ p.2 ∈ simplex m p.1}
  have hS : simplex (m + 1) t = e ⁻¹' T := by
    ext s
    have hs : s = Fin.snoc (Fin.init s) (s (Fin.last m)) := (Fin.snoc_init_self s).symm
    have hes : e s = (s (Fin.last m), Fin.init s) := by
      ext j
      · simp [e]
      · simp [e, Fin.init]
    rw [mem_preimage, hes, hs, snoc_mem_simplex]
    simp [T]
  have hT : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × (Fin m → ℝ) | 0 < p.1 ∧ p.1 < t} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    have h2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ simplex m p.1} := by
      have : {p : ℝ × (Fin m → ℝ) | p.2 ∈ simplex m p.1} =
          (⋂ i, {p : ℝ × (Fin m → ℝ) | 0 < p.2 i ∧ p.2 i < p.1}) ∩
            (Prod.snd ⁻¹' {s : Fin m → ℝ | StrictMono s}) := by
        ext p; simp [simplex]
      rw [this]
      refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
      · have hi : Measurable fun p : ℝ × (Fin m → ℝ) => p.2 i :=
          (by fun_prop : Continuous fun p : ℝ × (Fin m → ℝ) => p.2 i).measurable
        exact (measurableSet_lt measurable_const hi).inter (measurableSet_lt hi measurable_fst)
      · exact (measurableSet_strictMono m).preimage measurable_snd
    exact h1.inter h2
  have hsnoc : Continuous fun p : ℝ × (Fin m → ℝ) => (Fin.snoc p.2 p.1 : Fin (m + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa using continuous_fst
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply i).comp continuous_snd
  set G : ℝ × (Fin m → ℝ) → X := fun p => F (Fin.snoc p.2 p.1)
  have hG : Continuous G := hF.comp hsnoc
  set R : Set (ℝ × (Fin m → ℝ)) := Ioo 0 t ×ˢ cube m t
  have hTR : T ⊆ R := fun p hp => ⟨hp.1, simplex_subset_cube hp.1.2.le hp.2⟩
  have hGR : IntegrableOn G R (volume.prod volume) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedCube m t))).mono_set
      (prod_mono Ioo_subset_Icc_self (cube_subset_closedCube m t))
  rw [hS]
  calc ∫ s in e ⁻¹' T, F s = ∫ s in e ⁻¹' T, (F ∘ e.symm) (e s) := by simp
    _ = ∫ p in T, G p ∂(volume.prod volume) := by
        rw [he.setIntegral_preimage_emb e.measurableEmbedding]
        exact setIntegral_congr_fun hT fun p _ => by simp [G, hsymm]
    _ = ∫ p in R, T.indicator G p ∂(volume.prod volume) := by
        rw [setIntegral_indicator hT, inter_eq_right.2 hTR]
    _ = ∫ r in Ioo 0 t, ∫ s in cube m t, T.indicator G (r, s) :=
        setIntegral_prod _ (hGR.indicator hT)
    _ = ∫ r in Ioo 0 t, ∫ s in simplex m r, F (Fin.snoc s r) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have : (fun s => T.indicator G (r, s)) = (simplex m r).indicator fun s => G (r, s) := by
          ext s
          by_cases h : s ∈ simplex m r
          · simp [T, hr.1, hr.2, h]
          · simp [T, h]
        simp only [this]
        rw [setIntegral_indicator (measurableSet_simplex m r),
          inter_eq_right.2 (simplex_subset_cube hr.2.le)]
    _ = _ := by rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

open scoped ENNReal

/-- The map `s ↦ s ∘ σ` that relabels the times by a permutation. -/
noncomputable def relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm

lemma relabel_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → ℝ) : relabel σ s = s ∘ σ := by
  funext i
  simp [relabel, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

lemma measurePreserving_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (relabel σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ.symm

/-- Relabelings of the simplex by different permutations are disjoint. -/
lemma pairwise_disjoint_relabel_simplex (m : ℕ) (t : ℝ) :
    Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin m) => relabel σ '' simplex m t) := by
  intro σ τ hστ
  refine Set.disjoint_left.2 ?_
  rintro r ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
  rw [relabel_apply, relabel_apply] at he
  apply hστ
  have hrange : Set.range s' = Set.range s := by
    have h1 : s' = s ∘ σ ∘ τ.symm := by
      funext i
      have := congrFun he (τ.symm i)
      simpa using this
    rw [h1, Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
      Equiv.range_eq_univ, Set.image_univ]
  have hss : s' = s := (hs'.2.range_inj_of_wellFoundedLT hs.2).1 hrange
  subst hss
  exact Equiv.ext fun i => hs.2.injective (congrFun he i).symm

/-- **Symmetrization.** The integrals over the simplex of all relabelings of a function add up to
at most its integral over the cube. -/
lemma sum_lintegral_simplex_relabel_le {m : ℕ} (t : ℝ) (Y : (Fin m → ℝ) → ℝ≥0∞) :
    ∑ σ : Equiv.Perm (Fin m), ∫⁻ s in simplex m t, Y (s ∘ σ) ≤ ∫⁻ s in cube m t, Y s := by
  have h : ∀ σ : Equiv.Perm (Fin m),
      ∫⁻ s in simplex m t, Y (s ∘ σ) = ∫⁻ r in relabel σ '' simplex m t, Y r := fun σ => by
    rw [← (measurePreserving_relabel σ).setLIntegral_comp_emb
      (relabel σ).measurableEmbedding]
    simp only [relabel_apply]
  simp only [h]
  calc ∑ σ : Equiv.Perm (Fin m), ∫⁻ r in relabel σ '' simplex m t, Y r
      = ∑' σ : Equiv.Perm (Fin m), ∫⁻ r in relabel σ '' simplex m t, Y r := (tsum_fintype _).symm
    _ = ∫⁻ r in ⋃ σ : Equiv.Perm (Fin m), relabel σ '' simplex m t, Y r :=
        (lintegral_iUnion (fun σ => (relabel σ).measurableSet_image.2 (measurableSet_simplex m t))
          (pairwise_disjoint_relabel_simplex m t) _).symm
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun σ => ?_)
  rintro r ⟨s, hs, rfl⟩ i _
  rw [relabel_apply]
  exact ⟨(hs.1 (σ i)).1, (hs.1 (σ i)).2⟩

/-- The cube carries the product of the restricted Lebesgue measures. -/
lemma volume_restrict_cube (m : ℕ) (t : ℝ) :
    volume.restrict (cube m t) = Measure.pi fun _ : Fin m => volume.restrict (Ioo (0 : ℝ) t) := by
  rw [cube, volume_pi, Measure.restrict_pi_pi]

/-- Splitting off the first coordinate, as an upper bound (Tonelli without measurability). -/
lemma lintegral_pi_le_cons {k : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : (Fin (k + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ s, f s ∂(Measure.pi fun _ => μ) ≤
      ∫⁻ a, ∫⁻ w, f (Fin.cons a w) ∂(Measure.pi fun _ => μ) ∂μ := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  calc ∫⁻ s, f s ∂(Measure.pi fun _ => μ) = ∫⁻ s, (f ∘ e.symm) (e s) ∂(Measure.pi fun _ => μ) := by
        simp
    _ = ∫⁻ p, f (e.symm p) ∂(μ.prod (Measure.pi fun _ => μ)) :=
        he.lintegral_comp_emb e.measurableEmbedding _
    _ ≤ _ := by
        refine (lintegral_prod_le _).trans (le_of_eq ?_)
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- The `i`-th vertex `2 k + i` of the `k`-th pair. -/
def pairVertex {n : ℕ} (k : Fin n) (i : Fin 2) : Fin (2 * n) := ⟨2 * k + i, by omega⟩

/-- The product `Π_k b(s_{2k} - s_{2k+1})` of a two-point bound over the consecutive pairs. -/
noncomputable def pairProd (b : ℝ → ℝ) {n : ℕ} (s : Fin (2 * n) → ℝ) : ℝ :=
  ∏ k, b (s (pairVertex k 0) - s (pairVertex k 1))

lemma pairProd_cons (b : ℝ → ℝ) {n : ℕ} (a c : ℝ) (z : Fin (2 * n) → ℝ) :
    pairProd b (n := n + 1) (Fin.cons a (Fin.cons c z)) = b (a - c) * pairProd b z := by
  rw [pairProd, Fin.prod_univ_succ]
  congr 1

lemma pairProd_nonneg {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ b u) {n : ℕ} (s : Fin (2 * n) → ℝ) :
    0 ≤ pairProd b s :=
  Finset.prod_nonneg fun _ _ => hb _

/-- **The pair integral.** If every two-point bound integrates to at most `C` over `(0, t)`, the
product over `n` pairs integrates over the cube to at most `(t C)^n`. -/
lemma lintegral_cube_pairProd_le {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ b u) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ x, ∫⁻ y in Ioo 0 t, ENNReal.ofReal (b (x - y)) ≤ ENNReal.ofReal C) (n : ℕ) :
    ∫⁻ s in cube (2 * n) t, ENNReal.ofReal (pairProd b s) ≤ ENNReal.ofReal (t * C) ^ n := by
  set μ := volume.restrict (Ioo (0 : ℝ) t)
  induction n with
  | zero =>
    simp only [pairProd, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one,
      lintegral_const, Measure.restrict_apply_univ, one_mul, pow_zero, cube, volume_pi_pi]
    simp
  | succ n ih =>
    rw [volume_restrict_cube] at ih ⊢
    have hC0 : ∀ x, ENNReal.ofReal (b x) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    calc ∫⁻ s, ENNReal.ofReal (pairProd b s) ∂(Measure.pi fun _ : Fin (2 * (n + 1)) => μ)
        ≤ ∫⁻ a, ∫⁻ w, ENNReal.ofReal (pairProd b (n := n + 1) (Fin.cons a w))
            ∂(Measure.pi fun _ => μ) ∂μ := lintegral_pi_le_cons μ _
      _ ≤ ∫⁻ a, ∫⁻ c, ∫⁻ z, ENNReal.ofReal (pairProd b (n := n + 1) (Fin.cons a (Fin.cons c z)))
            ∂(Measure.pi fun _ => μ) ∂μ ∂μ :=
          lintegral_mono fun a => lintegral_pi_le_cons μ _
      _ = ∫⁻ a, ∫⁻ c, ENNReal.ofReal (b (a - c)) *
            ∫⁻ z, ENNReal.ofReal (pairProd b z) ∂(Measure.pi fun _ => μ) ∂μ ∂μ := by
          refine lintegral_congr fun a => lintegral_congr fun c => ?_
          simp only [pairProd_cons, ENNReal.ofReal_mul (hb _)]
          exact lintegral_const_mul' _ _ (hC0 _)
      _ ≤ ∫⁻ a, ∫⁻ c, ENNReal.ofReal (b (a - c)) * ENNReal.ofReal (t * C) ^ n ∂μ ∂μ :=
          lintegral_mono fun a => lintegral_mono fun c => by gcongr
      _ = ∫⁻ a, (∫⁻ c, ENNReal.ofReal (b (a - c)) ∂μ) * ENNReal.ofReal (t * C) ^ n ∂μ := by
          refine lintegral_congr fun a => ?_
          exact lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ∫⁻ _a, ENNReal.ofReal C * ENNReal.ofReal (t * C) ^ n ∂μ :=
          lintegral_mono fun a => by gcongr; exact hC a
      _ = ENNReal.ofReal (t * C) ^ (n + 1) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, pow_succ,
            ENNReal.ofReal_mul ht]
          ring

lemma continuous_pairProd {b : ℝ → ℝ} (hb : Continuous b) (n : ℕ) :
    Continuous (pairProd b (n := n)) := by
  unfold pairProd
  fun_prop

/-! ## B. The hafnian majorant -/

/-- The hafnian majorant `(2ⁿ n!)⁻¹ Σ_σ Π_k b(s_{σ(2k)} - s_{σ(2k+1)})`. For an even two-point
bound `b` it is the sum, over all pairings of the `2n` times, of the products of `b` over the
pairs: the bound on a Wick sum of a quasi-free state. -/
noncomputable def hafBound (b : ℝ → ℝ) (n : ℕ) (s : Fin (2 * n) → ℝ) : ℝ :=
  ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * n)), pairProd b (s ∘ σ)

lemma continuous_hafBound {b : ℝ → ℝ} (hb : Continuous b) (n : ℕ) :
    Continuous (hafBound b n) := by
  unfold hafBound
  refine continuous_const.mul (continuous_finsetSum _ fun σ _ => ?_)
  exact (continuous_pairProd hb n).comp (continuous_pi fun i => continuous_apply (σ i))

lemma hafBound_nonneg {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ b u) (n : ℕ) (s : Fin (2 * n) → ℝ) :
    0 ≤ hafBound b n s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pairProd_nonneg hb _)

/-- An even, integrable two-point bound integrates over any interval to at most its total
mass `2 ∫_0^∞ b`. -/
lemma lintegral_Ioo_le {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ b u) (hbe : ∀ u, b (-u) = b u)
    (hbi : Integrable b) (x t : ℝ) :
    ∫⁻ y in Ioo 0 t, ENNReal.ofReal (b (x - y)) ≤
      ENNReal.ofReal (2 * ∫ u in Ioi (0 : ℝ), b u) := by
  calc ∫⁻ y in Ioo 0 t, ENNReal.ofReal (b (x - y)) ≤ ∫⁻ y, ENNReal.ofReal (b (x - y)) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ENNReal.ofReal (b y) := lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (b y)) x
    _ = ENNReal.ofReal (∫ y, b y) := (ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ hb)).symm
    _ = _ := by
        rw [← integral_comp_abs]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        rcases abs_choice y with h | h <;> simp [h, hbe]

/-- **The hafnian bound.** The integral of the hafnian majorant over the simplex is at most
`(t B)ⁿ / n!`, where `B = ∫_0^∞ b`: the sum over pairings is compensated by the volume of the
simplex. -/
lemma setIntegral_simplex_hafBound_le {b : ℝ → ℝ} (hb : ∀ u, 0 ≤ b u) (hbe : ∀ u, b (-u) = b u)
    (hbc : Continuous b) (hbi : Integrable b) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in simplex (2 * n) t, hafBound b n s ≤
      (t * ∫ u in Ioi (0 : ℝ), b u) ^ n / n.factorial := by
  set B := ∫ u in Ioi (0 : ℝ), b u
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun u _ => hb u
  set N : ℝ := ((2 ^ n * n.factorial : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hafBound_nonneg hb n))
    (continuous_hafBound hbc n).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hmeas : ∀ σ : Equiv.Perm (Fin (2 * n)),
      Measurable fun s : Fin (2 * n) → ℝ => ENNReal.ofReal (pairProd b (s ∘ σ)) := fun σ =>
    ENNReal.measurable_ofReal.comp ((continuous_pairProd hbc n).comp
      (continuous_pi fun i => continuous_apply (σ i))).measurable
  calc ∫⁻ s in simplex (2 * n) t, ENNReal.ofReal (hafBound b n s)
      = ENNReal.ofReal N⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * n)),
          ∫⁻ s in simplex (2 * n) t, ENNReal.ofReal (pairProd b (s ∘ σ)) := by
        have hpt : ∀ s, ENNReal.ofReal (hafBound b n s) = ENNReal.ofReal N⁻¹ *
            ∑ σ : Equiv.Perm (Fin (2 * n)), ENNReal.ofReal (pairProd b (s ∘ σ)) := fun s => by
          rw [hafBound, ENNReal.ofReal_mul (inv_nonneg.2 hN.le),
            ENNReal.ofReal_sum_of_nonneg fun σ _ => pairProd_nonneg hb _]
        simp only [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun σ _ => hmeas σ]
    _ ≤ ENNReal.ofReal N⁻¹ * ∫⁻ s in cube (2 * n) t, ENNReal.ofReal (pairProd b s) := by
        gcongr
        exact sum_lintegral_simplex_relabel_le (m := 2 * n) t
          fun s => ENNReal.ofReal (pairProd b s)
    _ ≤ ENNReal.ofReal N⁻¹ * ENNReal.ofReal (t * (2 * B)) ^ n := by
        gcongr
        exact lintegral_cube_pairProd_le hb ht (lintegral_Ioo_le hb hbe hbi · t) n
    _ = ENNReal.ofReal ((t * B) ^ n / n.factorial) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le)]
        congr 1
        simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
        ring

/-! ## C. Chains of two-time kernels -/

section Chain

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The ordered product `k(s_{2n-1}, s_{2n-2}) ⋯ k(s_1, s_0)` of a two-time kernel over the
consecutive pairs of times. -/
noncomputable def chainIntegrand (k : ℝ → ℝ → 𝔸) : (n : ℕ) → (Fin (2 * n) → ℝ) → 𝔸
  | 0, _ => 1
  | n + 1, s => k (s ⟨2 * n + 1, by omega⟩) (s ⟨2 * n, by omega⟩) *
      chainIntegrand k n fun i => s ⟨i, by omega⟩

/-- The chain series `C₀ = 1`, `C_{n+1}(t) = ∫_0^t ∫_0^r k(r, q) C_n(q) dq dr`: the iterates of the
memory-kernel equation `x' = ∫_0^t k(t, q) x(q) dq`. -/
noncomputable def chainSeries (k : ℝ → ℝ → 𝔸) : ℕ → ℝ → 𝔸
  | 0, _ => 1
  | n + 1, t => ∫ r in (0 : ℝ)..t, ∫ q in (0 : ℝ)..r, k r q * chainSeries k n q

variable {k : ℝ → ℝ → 𝔸}

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
lemma continuous_chainIntegrand (hk : Continuous (Function.uncurry k)) (n : ℕ) :
    Continuous (chainIntegrand k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : chainIntegrand k (n + 1) = fun s => k (s ⟨2 * n + 1, by omega⟩) (s ⟨2 * n, by omega⟩) *
        chainIntegrand k n fun i => s ⟨i, by omega⟩ := rfl
    rw [h]
    have h1 : Continuous fun s : Fin (2 * (n + 1)) → ℝ =>
        ((s ⟨2 * n + 1, by omega⟩, s ⟨2 * n, by omega⟩) : ℝ × ℝ) := by fun_prop
    exact (hk.comp h1).mul (ih.comp (by fun_prop))

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
lemma chainIntegrand_snoc_snoc (k : ℝ → ℝ → 𝔸) (n : ℕ) (z : Fin (2 * n) → ℝ) (q r : ℝ) :
    chainIntegrand k (n + 1) (Fin.snoc (Fin.snoc z q) r : Fin (2 * n + 1 + 1) → ℝ) =
      k r q * chainIntegrand k n z := by
  simp only [chainIntegrand]
  congr 1
  · congr 1
    · simp [Fin.snoc]
    · simp [Fin.snoc]
  · congr 1
    funext i
    simp [Fin.snoc, Fin.castLT]

/-- A continuous primitive of a continuous function. -/
lemma continuous_primitive {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : Continuous f) : Continuous fun t => ∫ r in (0 : ℝ)..t, f r :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) 0

omit [CompleteSpace 𝔸] in
lemma continuous_inner_chain (hk : Continuous (Function.uncurry k)) {g : ℝ → 𝔸}
    (hg : Continuous g) : Continuous fun r => ∫ q in (0 : ℝ)..r, k r q * g q :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (f := fun r q => k r q * g q) (hk.mul (hg.comp continuous_snd)) continuous_id

omit [CompleteSpace 𝔸] in
lemma continuous_chainSeries (hk : Continuous (Function.uncurry k)) (n : ℕ) :
    Continuous (chainSeries k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_primitive (continuous_inner_chain hk ih)

/-- The chain series is the integral of the chain integrand over the simplex. -/
lemma chainSeries_eq_setIntegral (hk : Continuous (Function.uncurry k)) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : chainSeries k n t = ∫ s in simplex (2 * n) t, chainIntegrand k n s := by
  induction n generalizing t with
  | zero =>
    have h : simplex (2 * 0) t = univ := by
      ext s
      simp only [simplex, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hv : (volume : Measure (Fin (2 * 0) → ℝ)) univ = 1 := by
      rw [volume_pi, ← pi_univ, Measure.pi_pi]
      simp
    rw [h, Measure.restrict_univ]
    simp [chainSeries, chainIntegrand, measureReal_def, hv]
  | succ n ih =>
    have hc := continuous_chainIntegrand hk (n + 1)
    change _ = ∫ s in simplex (2 * n + 1 + 1) t, chainIntegrand k (n + 1) s
    rw [setIntegral_simplex_succ (m := 2 * n + 1) hc ht, chainSeries]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht] at hr
    have hc' : Continuous fun s : Fin (2 * n + 1) → ℝ =>
        chainIntegrand k (n + 1) (Fin.snoc s r : Fin (2 * n + 1 + 1) → ℝ) :=
      hc.comp (continuous_pi fun i => by
        induction i using Fin.lastCases with
        | last => simpa using continuous_const
        | cast i => simpa using continuous_apply i)
    rw [setIntegral_simplex_succ hc' hr.1]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hr.1] at hq
    simp only [chainIntegrand_snoc_snoc]
    rw [ih hq.1]
    exact ((ContinuousLinearMap.mul ℝ 𝔸 (k r q)).integral_comp_comm
      (integrableOn_simplex (continuous_chainIntegrand hk n) q)).symm

omit [CompleteSpace 𝔸] in
/-- A chain of kernels bounded by `b(r - q)` is bounded by the chain of `b`. -/
lemma norm_chainSeries_le {b : ℝ → ℝ} (hk : Continuous (Function.uncurry k)) (hbc : Continuous b)
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hkb : ∀ q r, 0 ≤ q → q ≤ r → ‖k r q‖ ≤ b (r - q)) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖chainSeries k n t‖ ≤ chainSeries (fun r q => b (r - q)) n t := by
  have hkb' : Continuous (Function.uncurry fun r q => b (r - q)) :=
    hbc.comp (continuous_fst.sub continuous_snd)
  induction n generalizing t with
  | zero => simpa [chainSeries] using h1
  | succ n ih =>
    simp only [chainSeries]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine intervalIntegral.integral_mono_on ht
      ((continuous_inner_chain hk (continuous_chainSeries hk n)).norm.intervalIntegrable _ _)
      ((continuous_inner_chain hkb' (continuous_chainSeries hkb' n)).intervalIntegrable _ _)
      fun r hr => ?_
    refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
    refine intervalIntegral.integral_mono_on hr.1
      (((hk.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_chainSeries hk n)).norm.intervalIntegrable _ _)
      ((((hbc.comp (continuous_const.sub continuous_id))).mul
        (continuous_chainSeries hkb' n)).intervalIntegrable _ _) fun q hq => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (hkb q r hq.1 hq.2) (ih hq.1) (norm_nonneg _)
      ((norm_nonneg _).trans (hkb q r hq.1 hq.2)))

end Chain

/-! ## D. The chain of a scalar two-point bound -/

section Scalar

variable {b : ℝ → ℝ}

lemma integral_sub_left_eq (b : ℝ → ℝ) (a r : ℝ) :
    ∫ q in a..r, b (r - q) = ∫ u in (0 : ℝ)..r - a, b u := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => b u) r, sub_self]

lemma integral_le_mass (hb : ∀ u, 0 ≤ b u) (hbi : IntegrableOn b (Ioi 0)) {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in (0 : ℝ)..r, b u ≤ ∫ u in Ioi (0 : ℝ), b u := by
  rw [intervalIntegral.integral_of_le hr]
  exact setIntegral_mono_set hbi (ae_of_all _ fun u => hb u)
    (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)

lemma continuous_sub_kernel (hbc : Continuous b) :
    Continuous (Function.uncurry fun r q : ℝ => b (r - q)) :=
  hbc.comp (continuous_fst.sub continuous_snd)

lemma chainSeries_sub_nonneg (hb : ∀ u, 0 ≤ b u) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ chainSeries (fun r q => b (r - q)) n t := by
  induction n generalizing t with
  | zero => simp [chainSeries]
  | succ n ih =>
    exact intervalIntegral.integral_nonneg ht fun r hr =>
      intervalIntegral.integral_nonneg hr.1 fun q hq => mul_nonneg (hb _) (ih hq.1)

/-- The chain of `b` is at most `(t B)ⁿ / n!`, with `B = ∫_0^∞ b`. -/
lemma chainSeries_sub_le (hb : ∀ u, 0 ≤ b u) (hbc : Continuous b) (hbi : IntegrableOn b (Ioi 0))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    chainSeries (fun r q => b (r - q)) n t ≤ (t * ∫ u in Ioi (0 : ℝ), b u) ^ n / n.factorial := by
  set B := ∫ u in Ioi (0 : ℝ), b u
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun u _ => hb u
  have hk := continuous_sub_kernel hbc
  induction n generalizing t with
  | zero => simp [chainSeries]
  | succ n ih =>
    simp only [chainSeries]
    calc ∫ r in (0 : ℝ)..t, ∫ q in (0 : ℝ)..r, b (r - q) * chainSeries (fun r q => b (r - q)) n q
        ≤ ∫ r in (0 : ℝ)..t, B ^ (n + 1) / n.factorial * r ^ n := by
          refine intervalIntegral.integral_mono_on ht
            ((continuous_inner_chain hk (continuous_chainSeries hk n)).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun r hr => ?_
          calc ∫ q in (0 : ℝ)..r, b (r - q) * chainSeries (fun r q => b (r - q)) n q
              ≤ ∫ q in (0 : ℝ)..r, b (r - q) * ((r * B) ^ n / n.factorial) := by
                refine intervalIntegral.integral_mono_on hr.1
                  (((hbc.comp (continuous_const.sub continuous_id)).mul
                    (continuous_chainSeries hk n)).intervalIntegrable _ _)
                  (((hbc.comp (continuous_const.sub continuous_id)).mul
                    continuous_const).intervalIntegrable _ _) fun q hq => ?_
                refine mul_le_mul_of_nonneg_left ((ih hq.1).trans ?_) (hb _)
                gcongr
                · exact mul_nonneg hq.1 hB
                · exact hq.2
            _ = (∫ q in (0 : ℝ)..r, b (r - q)) * ((r * B) ^ n / n.factorial) :=
                intervalIntegral.integral_mul_const _ _
            _ ≤ B * ((r * B) ^ n / n.factorial) := by
                refine mul_le_mul_of_nonneg_right ?_ (by have := hr.1; positivity)
                rw [integral_sub_left_eq, sub_zero]
                exact integral_le_mass hb hbi hr.1
            _ = B ^ (n + 1) / n.factorial * r ^ n := by ring
      _ = (t * B) ^ (n + 1) / (n + 1).factorial := by
          rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
          push_cast
          field_simp
          ring

/-- **The lower bound on the chain.** With the truncated mass `B_L = ∫_0^L b`, the chain of `b`
is at least `B_Lⁿ (t - n L)ⁿ / n!` once `t ≥ n L`: every pair can be placed within a window of
length `L`. -/
lemma le_chainSeries_sub (hb : ∀ u, 0 ≤ b u) (hbc : Continuous b) {L : ℝ} (hL : 0 ≤ L) (n : ℕ)
    {t : ℝ} (ht : n * L ≤ t) :
    (∫ u in (0 : ℝ)..L, b u) ^ n * (t - n * L) ^ n / n.factorial ≤
      chainSeries (fun r q => b (r - q)) n t := by
  set BL := ∫ u in (0 : ℝ)..L, b u
  have hBL : 0 ≤ BL := intervalIntegral.integral_nonneg hL fun u _ => hb u
  have hk := continuous_sub_kernel hbc
  have hin : ∀ m : ℕ, Continuous fun r => ∫ q in (0 : ℝ)..r,
      b (r - q) * chainSeries (fun r q => b (r - q)) m q :=
    fun m => continuous_inner_chain hk (continuous_chainSeries hk m)
  have hinner : ∀ m : ℕ, ∀ r : ℝ, Continuous fun q =>
      b (r - q) * chainSeries (fun r q => b (r - q)) m q :=
    fun m r => (hbc.comp (continuous_const.sub continuous_id)).mul (continuous_chainSeries hk m)
  induction n generalizing t with
  | zero => simp [chainSeries]
  | succ n ih =>
    push_cast at ht ⊢
    set a := (n + 1 : ℝ) * L
    have ha : 0 ≤ a := by positivity
    have hta : 0 ≤ t := ha.trans ht
    have haL : a = n * L + L := by simp only [a]; ring
    have hnL : 0 ≤ (n : ℝ) * L := by positivity
    -- the inner integral at a time `r ≥ a`
    have hg : ∀ r ∈ Icc a t, BL ^ (n + 1) / n.factorial * (r - a) ^ n ≤
        ∫ q in (0 : ℝ)..r, b (r - q) * chainSeries (fun r q => b (r - q)) n q := by
      intro r hr
      have hrL : 0 ≤ r - L := by linarith [hr.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hinner n r).intervalIntegrable 0 (r - L)) ((hinner n r).intervalIntegrable (r - L) r)]
      have h0 : 0 ≤ ∫ q in (0 : ℝ)..r - L, b (r - q) * chainSeries (fun r q => b (r - q)) n q :=
        intervalIntegral.integral_nonneg hrL fun q hq =>
          mul_nonneg (hb _) (chainSeries_sub_nonneg hb n hq.1)
      have h1 : BL ^ (n + 1) / n.factorial * (r - a) ^ n ≤
          ∫ q in r - L..r, b (r - q) * chainSeries (fun r q => b (r - q)) n q := by
        calc BL ^ (n + 1) / n.factorial * (r - a) ^ n
            = (∫ q in r - L..r, b (r - q)) * (BL ^ n * (r - a) ^ n / n.factorial) := by
              rw [integral_sub_left_eq, sub_sub_cancel]
              ring
          _ = ∫ q in r - L..r, b (r - q) * (BL ^ n * (r - a) ^ n / n.factorial) :=
              (intervalIntegral.integral_mul_const _ _).symm
          _ ≤ _ := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (((hbc.comp (continuous_const.sub continuous_id)).mul
                  continuous_const).intervalIntegrable _ _)
                ((hinner n r).intervalIntegrable _ _) fun q hq => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hb _)
              have hq' : (n : ℝ) * L ≤ q := by linarith [hq.1, hr.1]
              refine le_trans ?_ (ih hq')
              have hra : 0 ≤ r - a := by linarith [hr.1]
              have hp : (r - a) ^ n ≤ (q - n * L) ^ n :=
                pow_le_pow_left₀ hra (by linarith [hq.1]) n
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (pow_nonneg hBL n))
                (by positivity)
      linarith
    rw [chainSeries, ← intervalIntegral.integral_add_adjacent_intervals
      ((hin n).intervalIntegrable 0 a) ((hin n).intervalIntegrable a t)]
    have h0 : 0 ≤ ∫ r in (0 : ℝ)..a, ∫ q in (0 : ℝ)..r,
        b (r - q) * chainSeries (fun r q => b (r - q)) n q :=
      intervalIntegral.integral_nonneg ha fun r hr => intervalIntegral.integral_nonneg hr.1
        fun q hq => mul_nonneg (hb _) (chainSeries_sub_nonneg hb n hq.1)
    have h1 : BL ^ (n + 1) * (t - a) ^ (n + 1) / (n + 1).factorial =
        ∫ r in a..t, BL ^ (n + 1) / n.factorial * (r - a) ^ n := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
        (fun x => x ^ n), integral_pow, sub_self, Nat.factorial_succ]
      push_cast
      field_simp
      simp [zero_pow (Nat.succ_ne_zero n)]
    rw [h1]
    have h2 : ∫ r in a..t, BL ^ (n + 1) / n.factorial * (r - a) ^ n ≤
        ∫ r in a..t, ∫ q in (0 : ℝ)..r, b (r - q) * chainSeries (fun r q => b (r - q)) n q :=
      intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous fun r : ℝ => BL ^ (n + 1) / n.factorial * (r - a) ^ n
          ).intervalIntegrable a t) ((hin n).intervalIntegrable a t) hg
    linarith

/-- For an even two-point bound, the chain of `b(r - q)` is the product over consecutive pairs. -/
lemma chainIntegrand_sub_eq (hbe : ∀ u, b (-u) = b u) (n : ℕ) (s : Fin (2 * n) → ℝ) :
    chainIntegrand (fun r q => b (r - q)) n s = pairProd b s := by
  induction n with
  | zero => simp [chainIntegrand, pairProd]
  | succ n ih =>
    rw [chainIntegrand, ih, pairProd, pairProd, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    rw [← hbe, neg_sub]
    rfl

/-- The scaled defect of the `(m+1)`-th chain: if `c ≥ B_L^{m+1} (t - (m+1) L)^{m+1}/(m+1)!` with
`t = τ/ε`, then `(τ B)^{m+1}/(m+1)! - ε^{m+1} c ≤ (TB)^m/m! T (B - B_L) + (2TB)^m/m! B L ε`. -/
lemma defect_le {B BL L T ε τ c : ℝ} (m : ℕ) (hBL : 0 ≤ BL) (hBLB : BL ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hc : 0 ≤ c)
    (hcL : (m + 1 : ℕ) * L ≤ τ / ε →
      BL ^ (m + 1) * (τ / ε - (m + 1 : ℕ) * L) ^ (m + 1) / (m + 1).factorial ≤ c) :
    ε ^ (m + 1) * ((τ / ε * B) ^ (m + 1) / (m + 1).factorial - c) ≤
      (T * B) ^ m / m.factorial * (T * (B - BL)) + (2 * T * B) ^ m / m.factorial * (B * L * ε) := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : N = m + 1 := by simp [N]
  have hB : 0 ≤ B := hBL.trans hBLB
  have hT : 0 ≤ T := hτ.trans hτT
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hfac : ((m + 1).factorial : ℝ) = N * m.factorial := by
    rw [Nat.factorial_succ]; push_cast [hN]; ring
  have hx : ε ^ (m + 1) * (τ / ε * B) ^ (m + 1) = (τ * B) ^ (m + 1) := by
    rw [← mul_pow]; congr 1; field_simp
  have hN2 : N ≤ 2 ^ m := by rw [hN]; exact_mod_cast Nat.lt_two_pow_self
  have hxm : (τ * B) ^ m ≤ (T * B) ^ m := pow_le_pow_left₀ (by positivity) (by gcongr) m
  have hTm : (T * B) ^ m ≤ (2 * T * B) ^ m := pow_le_pow_left₀ (by positivity) (by nlinarith) m
  have h1 : 0 ≤ (T * B) ^ m / m.factorial * (T * (B - BL)) := by
    have := sub_nonneg.2 hBLB; positivity
  rw [mul_sub, mul_div_assoc', hx, hfac]
  by_cases hcase : N * L ≤ τ / ε
  · -- the chain is long enough to fit the lower bound
    have hy0 : 0 ≤ τ - N * L * ε := by
      have := (le_div_iff₀ hε).1 hcase; linarith
    set y := BL * (τ - N * L * ε)
    have hy : 0 ≤ y := mul_nonneg hBL hy0
    have hxy : y ≤ τ * B := by
      calc y ≤ B * τ := mul_le_mul hBLB (by nlinarith [mul_nonneg (mul_nonneg
            (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ N) hL) hε.le]) hy0 hB
        _ = τ * B := mul_comm _ _
    have hyc : y ^ (m + 1) / (N * m.factorial) ≤ ε ^ (m + 1) * c := by
      have h := mul_le_mul_of_nonneg_left (hcL hcase) (pow_nonneg hε.le (m + 1))
      refine le_trans (le_of_eq ?_) (hfac ▸ h)
      have he : ε * (τ / ε - N * L) = τ - N * L * ε := by field_simp
      simp only [y, ← he, mul_pow]
      ring
    have hpow : (τ * B) ^ (m + 1) - y ^ (m + 1) ≤ (τ * B - y) * N * (τ * B) ^ m := by
      calc (τ * B) ^ (m + 1) - y ^ (m + 1) ≤ |(τ * B) ^ (m + 1) - y ^ (m + 1)| := le_abs_self _
        _ ≤ |τ * B - y| * ((m + 1 : ℕ) : ℝ) * max |τ * B| |y| ^ (m + 1 - 1) :=
          abs_pow_sub_pow_le _ _ _
        _ = (τ * B - y) * N * (τ * B) ^ m := by
          rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg (by positivity : 0 ≤ τ * B),
            abs_of_nonneg hy, max_eq_left hxy, Nat.add_sub_cancel]
    have hdiff : τ * B - y ≤ T * (B - BL) + N * (B * L * ε) := by
      have : τ * B - y = τ * (B - BL) + N * (BL * L * ε) := by simp only [y]; ring
      rw [this]
      gcongr
    calc (τ * B) ^ (m + 1) / (N * m.factorial) - ε ^ (m + 1) * c
        ≤ ((τ * B) ^ (m + 1) - y ^ (m + 1)) / (N * m.factorial) := by
          rw [sub_div]; linarith
      _ ≤ (τ * B - y) * N * (τ * B) ^ m / (N * m.factorial) := by gcongr
      _ = (τ * B) ^ m / m.factorial * (τ * B - y) := by
          have : N ≠ 0 := by rw [hN]; positivity
          field_simp
      _ ≤ (T * B) ^ m / m.factorial * (T * (B - BL) + N * (B * L * ε)) := by
          gcongr
      _ ≤ (T * B) ^ m / m.factorial * (T * (B - BL)) +
          (2 * T * B) ^ m / m.factorial * (B * L * ε) := by
          rw [mul_add]
          refine add_le_add_right ?_ ((T * B) ^ m / m.factorial * (T * (B - BL)))
          calc (T * B) ^ m / m.factorial * (N * (B * L * ε))
              = N * (T * B) ^ m / m.factorial * (B * L * ε) := by ring
            _ ≤ 2 ^ m * (T * B) ^ m / m.factorial * (B * L * ε) := by gcongr
            _ = (2 * T * B) ^ m / m.factorial * (B * L * ε) := by
                rw [mul_assoc 2, mul_pow (2 : ℝ)]
  · -- a short time: the whole term is small
    push Not at hcase
    have hτN : τ < N * L * ε := by
      have := (div_lt_iff₀ hε).1 hcase; linarith
    have hc' : 0 ≤ ε ^ (m + 1) * c := by positivity
    calc (τ * B) ^ (m + 1) / (N * m.factorial) - ε ^ (m + 1) * c
        ≤ (τ * B) ^ m / m.factorial * (τ * B / N) := by
          have : N ≠ 0 := by rw [hN]; positivity
          rw [pow_succ]
          have : (τ * B) ^ m * (τ * B) / (N * m.factorial) =
              (τ * B) ^ m / m.factorial * (τ * B / N) := by field_simp
          linarith
      _ ≤ (2 * T * B) ^ m / m.factorial * (B * L * ε) := by
          have hNp : 0 < N := by rw [hN]; positivity
          gcongr (?_ / _) * ?_
          · exact hxm.trans hTm
          · rw [div_le_iff₀ hNp]; nlinarith
      _ ≤ _ := le_add_of_nonneg_left h1

end Scalar

end TimeOrdered
