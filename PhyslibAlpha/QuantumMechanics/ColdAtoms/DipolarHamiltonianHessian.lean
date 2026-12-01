/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFloquetBranch

/-!
# Reciprocity of the continuum spinor interaction

Momentum reflection and exchange of spin indices determine the adjoints of the BdG vertices.

## i. Overview

The Fourier multipliers act on ordinary three-dimensional L² amplitudes. Complex conjugation
reflects the transfer momentum. This accounts for the sign in the particle-hole vertex.

## ii. Key results

- `transfer_adjoint` gives the adjoint relation for a pair of Fourier symbols.
- `transfer_conjugate` gives the corresponding relation for spatial conjugation.
- `Reciprocal.hessian_symmetric` proves symmetry of the full real-linear continuum Hessian.
- `spinOne_finrank_reduced` computes the dimension loss on a relative-periodic spin-one branch.

## iii. Table of contents

- A. Fourier multipliers and conjugation
- B. Spin exchange
- C. The Hamiltonian period map

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHamiltonianHessian

open MeasureTheory DipolarEuclidean DipolarFloquetResolvent DipolarBogoliubovGenerator
open DipolarFloquetBranch
open scoped FourierTransform ComplexConjugate

/-! ## A. Fourier multipliers and conjugation -/

private lemma bar_ae (u : Amp) : ⇑(barA u) =ᵐ[volume] fun x => conj (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

private def reflectL : Amp →ₗᵢ[ℂ] Amp :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

private lemma reflect_ae (u : Amp) : ⇑(reflectL u) =ᵐ[volume] fun k => u (-k) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

private lemma ae_neg {p : Wave → Prop} (h : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂volume, p (-x) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae h

private lemma fourier_bar (u : Amp) : 𝓕 (barA u) = barA (reflectL (𝓕 u)) := by
  apply DenseRange.induction_on (p := fun v : Amp => 𝓕 (barA v) = barA (reflectL (𝓕 v)))
    (SchwartzMap.denseRange_toLpCLM (E := Wave) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) u
  · apply isClosed_eq
    · exact (Lp.fourierTransformₗᵢ Wave ℂ).continuous.comp barA.continuous
    · exact barA.continuous.comp
        (reflectL.continuous.comp (Lp.fourierTransformₗᵢ Wave ℂ).continuous)
  intro f
  let c := f.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hc : barA (f.toLp 2 volume) = c.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [bar_ae (f.toLp 2 volume), f.coeFn_toLp 2 volume, c.coeFn_toLp 2 volume]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  change 𝓕 (barA (f.toLp 2 volume)) = barA (reflectL (𝓕 (f.toLp 2 volume)))
  rw [hc, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 c).coeFn_toLp 2 volume, bar_ae (reflectL ((𝓕 f).toLp 2 volume)),
    reflect_ae ((𝓕 f).toLp 2 volume), ae_neg ((𝓕 f).coeFn_toLp 2 volume)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [c, SchwartzMap.postcompCLM_apply, inner_neg_right, ← Complex.exp_conj, smul_eq_mul,
    show conj (2 : ℂ) = 2 by norm_num [map_ofNat]]

private lemma fourier_bar_ae (u : Amp) :
    ⇑(𝓕 (barA u) : Amp) =ᵐ[volume] fun k => conj ((𝓕 u : Amp) (-k)) := by
  rw [fourier_bar]
  filter_upwards [bar_ae (reflectL (𝓕 u)), reflect_ae (𝓕 u)] with k h₁ h₂
  rw [h₁, h₂]

/-- The adjoint is obtained by conjugating the symbol at the same momentum. -/
lemma transfer_adjoint {m n : Symbol} (hm : ∀ k, conj (m.toFun k) = n.toFun k) (u v : Amp) :
    inner ℂ (transfer m u) v = inner ℂ u (transfer n v) := by
  rw [← Lp.inner_fourier_eq (transfer m u) v, ← Lp.inner_fourier_eq u (transfer n v),
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transfer_hat m u, transfer_hat n v] with k h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply, map_mul, hm]
  ring

/-- Conjugating a spatial mean field conjugates and reflects its transfer symbol. -/
lemma transfer_conjugate {m n : Symbol} (hm : ∀ k, conj (m.toFun (-k)) = n.toFun k) (u : Amp) :
    barA (transfer m u) = transfer n (barA u) := by
  apply (Lp.fourierTransformₗᵢ Wave ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_bar_ae (transfer m u), ae_neg (transfer_hat m u),
    transfer_hat n (barA u), fourier_bar_ae u] with k h₁ h₂ h₃ h₄
  change (𝓕 (barA (transfer m u)) : Amp) k = (𝓕 (transfer n (barA u)) : Amp) k
  rw [h₁, h₂, h₃, h₄, map_mul, hm]

/-! ## B. Spin exchange -/

/-- Exchange of the two density pairs and simultaneous reversal of their spin indices.
Momentum reflection is included in the reversal law. -/
structure Reciprocal (m : Coupling) : Prop where
  /-- The two bilinear density factors in the interaction energy are interchangeable. -/
  exchange : ∀ i j k l p, (m i (j, k, l)).toFun p = (m j (i, l, k)).toFun (-p)
  /-- Taking the complex conjugate transposes both spin matrix elements. -/
  reverse : ∀ i j k l p, conj ((m i (j, k, l)).toFun (-p)) = (m l (k, j, i)).toFun p

private lemma entry_flip (a b : Spin) (p : Wave) : dipoleEntry a b (-p) = dipoleEntry b a p := by
  simp [dipoleEntry, PiLp.neg_apply, neg_div, eq_comm, mul_comm]

private lemma entry_even (a b : Spin) (p : Wave) : dipoleEntry a b (-p) = dipoleEntry a b p := by
  simp [dipoleEntry, PiLp.neg_apply, neg_div]

/-- Contact density, contact spin exchange, and the full dipolar tensor obey reciprocity
for arbitrary real coupling strengths. -/
lemma spinOne_reciprocal (g₀ g₁ c : ℝ) : Reciprocal (spinOneCoupling g₀ g₁ c) := by
  constructor <;> intro i j k l p
  · change physicalSymbol _ _ _ _ _ _ = physicalSymbol _ _ _ _ _ _
    unfold physicalSymbol
    congr 1
    · simp [and_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [entry_flip, spinWeight, eq_comm (a := b) (b := a),
        mul_comm (DipolarSpinor.spinOne b _ _)]
  · change conj (physicalSymbol _ _ _ _ _ _) = physicalSymbol _ _ _ _ _ _
    unfold physicalSymbol
    rw [map_add, map_sum]
    congr 1
    · split_ifs <;> simp_all
    · apply Finset.sum_congr rfl
      intro a _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [spinWeight, map_mul, Complex.conj_ofReal, entry_even]
      exact congrArg (_ * ·) (congrArg₂ (· * ·) ((DipolarSpinor.spinOne_isHermitian a).apply l i)
        ((DipolarSpinor.spinOne_isHermitian b).apply k j))

private lemma barB_ae (b : Bdd) : ⇑(barB b) =ᵐ[volume] fun x => conj (b x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL b

private lemma mult_adjoint (b : Bdd) (u v : Amp) :
    inner ℂ u (mult b v) = inner ℂ (mult (barB b) u) v := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae b v, mult_ae (barB b) u, barB_ae b] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply]
  simp [mul_assoc, mul_comm, mul_left_comm]

private def pair (u v : Amp) : ℝ := (inner ℂ u v).re

private lemma pair_comm (u v : Amp) : pair u v = pair v u := by
  simpa only [pair, Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) v u)

private lemma pair_bar (u v : Amp) : pair (barA u) v = pair u (barA v) := by
  have he : inner ℂ (barA u) v = conj (inner ℂ u (barA v)) := by
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [bar_ae u, bar_ae v] with x h₁ h₂
    simp [h₁, h₂, RCLike.inner_apply]
  simpa only [pair, Complex.conj_re] using congrArg Complex.re he

private def densityLeg (b : Spin → Bdd) (v : X) (a d : Spin) :=
  mult (barB (b a)) (v d)

private lemma conjugate_leg (b : Spin → Bdd) (v : X) (a d : Spin) :
    barA (densityLeg b v a d) = mult (b a) (barA (v d)) := by
  apply Lp.ext
  filter_upwards [bar_ae (densityLeg b v a d), mult_ae (barB (b a)) (v d),
    mult_ae (b a) (barA (v d)), barB_ae (b a), bar_ae (v d)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, densityLeg, h₂, h₃, h₄, h₅, map_mul, RingHomCompTriple.comp_apply]
  simp

private lemma background_leg {b : Spin → Bdd} {u : X}
    (hu : ∀ i, ⇑(b i) =ᵐ[volume] ⇑(u i)) (j k : Spin) :
    barA (densityLeg b u j k) = densityLeg b u k j := by
  rw [conjugate_leg]
  apply Lp.ext
  filter_upwards [mult_ae (b j) (barA (u k)), mult_ae (barB (b k)) (u j),
    barB_ae (b k), bar_ae (u k), hu j, hu k] with x h₁ h₂ h₃ h₄ h₅ h₆
  change mult (b j) (barA (u k)) x = mult (barB (b k)) (u j) x
  rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_comm]

/-- Hermiticity of the frozen multiplication field is inherited from the self-consistent
density pair, including for arbitrary nonuniform complex backgrounds. -/
lemma Reciprocal.frozen_conjugate {m : Coupling} (h : Reciprocal m) (b : Spin → Bdd) (u : X)
    (hu : ∀ i, ⇑(b i) =ᵐ[volume] ⇑(u i)) (f : Spin → Inputs → Bdd)
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (m i q) (b q.1) (u q.2.1)))
    (i j k l : Spin) : barB (f i (j, k, l)) = f l (k, j, i) := by
  have he : barA (pairField (m i (j, k, l)) (b j) (u k)) =
      pairField (m l (k, j, i)) (b k) (u j) :=
    (transfer_conjugate (h.reverse i j k l) _).trans
      (congrArg (transfer (m l (k, j, i))) (background_leg hu j k))
  apply Lp.ext
  exact (barB_ae _).trans (((hf i (j, k, l)).fun_comp conj).trans
    ((bar_ae _).symm.trans (he ▸ (hf l (k, j, i)).symm)))

private lemma adjoint_symbol {m : Coupling} (h : Reciprocal m) (i j k l : Spin) (p : Wave) :
    conj ((m i (j, k, l)).toFun p) = (m k (l, i, j)).toFun p := by
  simpa using (h.reverse i j k l (-p)).trans (h.exchange l k j i (-p))

private lemma normal_pair {m : Coupling} (h : Reciprocal m) (i j k l : Spin) (x y : Amp) :
    pair x (transfer (m i (j, k, l)) y) = pair y (transfer (m k (l, i, j)) x) := by
  rw [pair_comm x]
  exact congrArg Complex.re (transfer_adjoint (adjoint_symbol h i j k l) y x)

private lemma anomalous_pair {m : Coupling} (h : Reciprocal m) (i j k l : Spin) (x y : Amp) :
    pair x (transfer (m i (j, k, l)) (barA y)) = pair y (transfer (m j (i, l, k)) (barA x)) := by
  rw [normal_pair h, pair_bar, transfer_conjugate (h.reverse k l i j)]

private abbrev Legs := Spin × Inputs

private def reverseLegs : Legs ≃ Legs where
  toFun | (i, j, k, l) => (l, k, j, i)
  invFun | (i, j, k, l) => (l, k, j, i)
  left_inv _ := rfl
  right_inv _ := rfl

private def adjointLegs : Legs ≃ Legs where
  toFun | (i, j, k, l) => (k, l, i, j)
  invFun | (i, j, k, l) => (k, l, i, j)
  left_inv _ := rfl
  right_inv _ := rfl

private def exchangeLegs : Legs ≃ Legs where
  toFun | (i, j, k, l) => (j, i, l, k)
  invFun | (i, j, k, l) => (j, i, l, k)
  left_inv _ := rfl
  right_inv _ := rfl

private def frozenTerm (f : Spin → Inputs → Bdd) (x y : X) : Legs → ℝ
  | (i, j, k, l) => pair (x i) (mult (f i (j, k, l)) (y l))

private def normalTerm (m : Coupling) (b : Spin → Bdd) (x y : X) : Legs → ℝ
  | (i, j, k, l) => pair (densityLeg b x l i) (transfer (m i (j, k, l)) (densityLeg b y j k))

private def holeTerm (m : Coupling) (b : Spin → Bdd) (x y : X) : Legs → ℝ
  | (i, j, k, l) => pair (densityLeg b x l i)
      (transfer (m i (j, k, l)) (barA (densityLeg b y k j)))

private lemma hessian_pair (m : Coupling) (b : Spin → Bdd) (f : Spin → Inputs → Bdd) (x y : X) :
    (∑ i, pair (x i) (hessian m b f y i)) = (∑ s, frozenTerm f x y s) +
      (∑ s, normalTerm m b x y s) + ∑ s, holeTerm m b x y s := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change pair (x i) ((∑ q, vertexDerivative (m i q) b (f i q) q) y) = _
  simp only [pair, sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  rintro ⟨j, k, l⟩ _
  simp only [vertexDerivative, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_add, inner_add_right, Complex.add_re, frozenTerm,
    normalTerm, holeTerm, pair, densityLeg, mult_adjoint (b l), add_assoc]
  rw [← conjugate_leg b y k j]
  rfl

private lemma massSlope_pair (x y : X) : massSlope y x = 2 * ∑ i, pair (x i) (y i) := by
  rw [Finset.mul_sum]
  simp only [massSlope, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [two_nsmul, two_mul, pair_comm (x i)]
  rfl

/-- Real symmetry on the full amplitude space, assuming only vertex reciprocity and
self-consistency of the background and frozen fields. Perturbations need only be in L². -/
lemma Reciprocal.hessian_symmetric {m : Coupling} (h : Reciprocal m) (b : Spin → Bdd) (u : X)
    (hu : ∀ i, ⇑(b i) =ᵐ[volume] ⇑(u i)) (f : Spin → Inputs → Bdd)
    (hf : ∀ i q, ⇑(f i q) =ᵐ[volume] ⇑(pairField (m i q) (b q.1) (u q.2.1))) (x y : X) :
    massSlope (hessian m b f x) y = massSlope (hessian m b f y) x := by
  rw [massSlope_pair, massSlope_pair, hessian_pair, hessian_pair]
  congr 2
  · congr 1
    · apply Fintype.sum_equiv reverseLegs
      rintro ⟨i, j, k, l⟩
      change pair (y i) (mult (f i (j, k, l)) (x l)) =
        pair (x l) (mult (f l (k, j, i)) (y i))
      rw [pair, mult_adjoint, h.frozen_conjugate b u hu f hf, ← pair, pair_comm]
    · apply Fintype.sum_equiv adjointLegs
      rintro ⟨i, j, k, l⟩
      exact normal_pair h i j k l _ _
  · apply Fintype.sum_equiv exchangeLegs
    rintro ⟨i, j, k, l⟩
    exact anomalous_pair h i j k l _ _

/-! ## C. The Hamiltonian period map -/

/-- Complex-linear preservation of particle number preserves the canonical symplectic
pairing on any finite family of Hilbert amplitudes. -/
lemma symplectic_of_particleNumber {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : (ι → H) →L[ℂ] (ι → H))
    (hU : ∀ x, particleNumber (U x) = particleNumber x) (x y : ι → H) :
    symplecticPair (U x) (U y) = symplecticPair x y := by
  let u := Complex.I • x
  have hd := (particleNumber_hasFDerivAt (U u)).comp u (U.restrictScalars ℝ).hasFDerivAt
  have he := (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v => (hU v).symm))).unique
    (particleNumber_hasFDerivAt u)
  change massSlope (Complex.I • U x) (U y) = _
  rw [← U.map_smul]
  exact DFunLike.congr_fun he y

open Set Filter
open scoped Topology

/-- A reciprocal interaction on a self-consistent background has a symplectic Dyson
return whenever the free frames preserve particle number and the removed phase has unit norm. -/
lemma Reciprocal.periodMap_symplectic {a : Background} (hm : Reciprocal a.m) {P : ℝ}
    (hP : 0 < P) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hF : ∀ t ∈ Icc 0 P, ∀ x, particleNumber (a.frame t x) = particleNumber x)
    (hB : ∀ t ∈ Icc 0 P, ∃ u : X, (∀ i, ⇑(a.b t i) =ᵐ[volume] ⇑(u i)) ∧
      ∀ i q, ⇑(a.f t i q) =ᵐ[volume] ⇑(pairField (a.m i q) (a.b t q.1) (u q.2.1)))
    (x y : X) : symplecticPair (a.periodMap hP ζ x) (a.periodMap hP ζ y) = symplecticPair x y := by
  apply periodMap_symplectic_of_generator
  · intro t ht
    obtain ⟨u, hu, hf⟩ := hB t ht
    exact inFrame_skew_of_hessian a (t := t)
      (symplectic_of_particleNumber (a.frame t).toContinuousLinearMap (hF t ht))
      (hm.hessian_symmetric (a.b t) u hu (a.f t) hf)
  · let W : X →L[ℂ] X := (star ζ) • ((a.frame P).trans (a.frame 0).symm).toContinuousLinearMap
    change ∀ v w : X, symplecticPair (W v) (W w) = symplecticPair v w
    apply symplectic_of_particleNumber W
    intro z
    have he := hF 0 (left_mem_Icc.mpr hP.le) ((a.frame 0).symm (a.frame P z))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    calc
      particleNumber (W z) = particleNumber ((a.frame 0).symm (a.frame P z)) := by
        simp [W, particleNumber, norm_smul, hζ]
      _ = particleNumber z := he.symm.trans (hF P (right_mem_Icc.mpr hP.le) z)

/-- On a smooth spin-one GP branch the symplectic law follows from the contact and
dipole coefficients, self-consistency, and particle-number preservation by the free frame. -/
lemma branch_symplectic {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    (hm : Reciprocal a.m)
    (hF : ∀ t ∈ Icc 0 P, ∀ x, particleNumber (a.frame t x) = particleNumber x)
    (s : ℝ) (x y : X) :
    symplecticPair (a.periodMap hP (phase s) x) (a.periodMap hP (phase s) y) =
      symplecticPair x y := by
  apply hm.periodMap_symplectic hP (by simp [phase, Complex.norm_exp]) hF
  intro t ht
  obtain ⟨b, _, hb, _, hs, _, hf, _⟩ := h.dynamics t ht
  exact ⟨a.frame t (Y (n, t)), hb ▸ hs.self_of_nhds, hf⟩

/-- Dimension loss after fixing mass and taking the phase quotient for the physical
spin-one tensor. The ambient L² space is unrestricted. -/
lemma spinOne_finrank_reduced {a Y n P} (h : IsBranchAt a Y n P) (hP : 0 < P)
    {g₀ g₁ d : ℝ} (hm : a.m = spinOneCoupling g₀ g₁ d)
    (hF : ∀ t ∈ Icc 0 P, ∀ x, particleNumber (a.frame t x) = particleNumber x)
    {θ : ℝ → ℝ} {c : ℝ} (hθ : HasDerivAt θ c n)
    (hn : (fun r => particleNumber (Y (r, 0))) =ᶠ[𝓝 n] id)
    (hret : (fun r => a.restore P (phase (θ n)) (Y (r, P))) =ᶠ[𝓝 n]
      fun r => phase (θ r - θ n) • Y (r, 0))
    [FiniteDimensional ℝ (LinearMap.ker ((a.periodMap hP (phase (θ n))).toLinearMap -
      LinearMap.id))] :
    let M := (a.periodMap hP (phase (θ n))).toLinearMap
    let hg := h.periodMap_phase hP (by simpa [phase_zero] using hret.self_of_nhds)
    let hω := branch_symplectic h hP (hm ▸ spinOne_reciprocal g₀ g₁ d) hF (θ n)
    let hℓ := massSlope_of_symplectic (M := M) hω hg
    let T := LinearMap.FixedLine.tangentMap M (ℓ := (massSlope (Y (n, 0))).toLinearMap) hℓ
    let ht := LinearMap.FixedLine.tangent_fixed M hg hℓ (massSlope_phase (Y (n, 0)))
    Module.finrank ℝ (LinearMap.ker (LinearMap.FixedLine.quotientMap T ht - LinearMap.id)) +
      (if c = 0 then 2 else 1) = Module.finrank ℝ (LinearMap.ker (M - LinearMap.id)) :=
  h.finrank_symplectic hP hθ hn hret
    (branch_symplectic h hP (hm ▸ spinOne_reciprocal g₀ g₁ d) hF (θ n))

end ColdAtoms.DipolarHamiltonianHessian
