/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiScaling
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Logic.Equiv.Fintype

/-!
# Partial trace of the microscopic pair commutator

Integrating the interaction commutator over the unobserved particles gives the first collision term.

## i. Overview

In a pure-state density kernel the interactions among spectators cancel pointwise.
The remaining interactions give identical integrals by Bose symmetry and invariance of
product volume. The identity holds off the diagonal of the observed particle as well.

## ii. Key results

- `gpCollision_ae` gives the exact first collision integral for arbitrary square-integrable states
  with bosonic spectator symmetry.
- `close_pair_mass_le` controls the probability of a tagged pair occupying a repulsive core.

## iii. Table of contents

- A. The microscopic interaction
- B. Repulsive pair energy

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, Ann. of Math. 172 (2010), 291–370.
-/

/-! ## A. The microscopic interaction -/

@[expose] public noncomputable section

namespace ColdAtoms.MicroscopicCollision

open MeasureTheory GrossPitaevskiiScaling
open scoped ComplexConjugate

variable {n : ℕ}

/-- Coordinates of the unobserved particles in three-dimensional physical space. -/
abbrev Config (n : ℕ) := Fin n → Position

/-- Total potential seen when the distinguished particle is at `x`. The spectator
energy can contain all interactions between unobserved particles. -/
def potential (V : Position → ℝ) (S : Config n → ℝ) (x : Position) (q : Config n) : ℝ :=
  S q + ∑ j, V (x - q j)

/-- Density kernel of a pure wave function with common spectator coordinates. -/
def density (ψ : Position → Config n → ℂ) (x y : Position) (q : Config n) : ℂ :=
  ψ x q * conj (ψ y q)

/-- Almost-everywhere symmetry in the coordinates of the unobserved particles. -/
def SymmetricSlice (f : Config n → ℂ) : Prop :=
  ∀ e : Equiv.Perm (Fin n), (fun q => f (q ∘ e)) =ᵐ[volume] f

private def term (V : Position → ℝ) (ψ : Position → Config n → ℂ)
    (x y : Position) (j : Fin n) (q : Config n) : ℂ :=
  ((V (x - q j) - V (y - q j) : ℝ) : ℂ) * density ψ x y q

private lemma integral_term_eq (V : Position → ℝ) (ψ : Position → Config n → ℂ)
    (x y : Position) (hsx : SymmetricSlice (ψ x)) (hsy : SymmetricSlice (ψ y)) (i j : Fin n) :
    ∫ q, term V ψ x y j q = ∫ q, term V ψ x y i q := by
  let e := Equiv.swap i j
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Position) e
  have he (q : Config n) : F q = q ∘ e.symm := by
    funext k
    change (Equiv.piCongrLeft (fun _ : Fin n => Position) e q) k = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin n => Position) e).integral_comp'
    (term V ψ x y i)]
  apply integral_congr_ae
  filter_upwards [hsx e.symm, hsy e.symm] with q hqx hqy
  change term V ψ x y j q = term V ψ x y i (F q)
  simp only [term, density, he, hqx, hqy, Function.comp_apply]
  simp [e]

private lemma integrable_term {V : Position → ℝ} (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) {ψ : Position → Config n → ℂ} {x y : Position}
    (hx : MemLp (ψ x) 2 volume) (hy : MemLp (ψ y) 2 volume) (j : Fin n) :
    Integrable (term V ψ x y j) := by
  have hd : Integrable (density ψ x y) := by
    have hg : MemLp (fun q => conj (ψ y q)) 2 volume :=
      hy.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hy.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun q => by simp)
    exact hx.integrable_mul hg
  apply hd.bdd_mul (c := M + M)
  · exact (Complex.continuous_ofReal.measurable.comp
      ((hV.comp (measurable_const.sub (measurable_pi_apply j))).sub
        (hV.comp (measurable_const.sub (measurable_pi_apply j))))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun q => by
      simpa only [Complex.norm_real] using
        (norm_sub_le (V (x - q j)) (V (y - q j))).trans (add_le_add (hb _) (hb _))

/-- For any bounded measurable pair potential the partial trace of the interaction
commutator equals the number of spectators times the collision with one tagged spectator. -/
lemma partialTrace_commutator (V : Position → ℝ) (hV : Measurable V) {M : ℝ}
    (hb : ∀ x, ‖V x‖ ≤ M) (S : Config n → ℝ) (ψ : Position → Config n → ℂ)
    (x y : Position) (hsx : SymmetricSlice (ψ x)) (hsy : SymmetricSlice (ψ y))
    (hx : MemLp (ψ x) 2 volume) (hy : MemLp (ψ y) 2 volume) (i : Fin n) :
    (∫ q, ((potential V S x q - potential V S y q : ℝ) : ℂ) * density ψ x y q) =
      n * ∫ q, ((V (x - q i) - V (y - q i) : ℝ) : ℂ) * density ψ x y q := by
  calc
    _ = ∫ q, ∑ j, term V ψ x y j q := by
      congr 1
      funext q
      simp only [potential, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
        Finset.sum_mul, term]
    _ = ∑ j : Fin n, ∫ q, term V ψ x y j q :=
      integral_finsetSum _ fun j _ => integrable_term hV hb hx hy j
    _ = n * ∫ q, term V ψ x y i q := by
      simp_rw [integral_term_eq V ψ x y hsx hsy i]
      simp

/-- The two-body reduced density kernel with a common second-particle coordinate. -/
def twoParticleDiagonal (ψ : Position → Config (n + 1) → ℂ) (x y z : Position) : ℂ :=
  ∫ q : Config n, density ψ x y (Fin.cons z q)

/-- The physical GP pair potential for a system with `N` particles. -/
def scaledPair (V : Position → ℝ) (N : ℕ) (u : Position) : ℝ :=
  (N : ℝ) ^ 2 * V ((N : ℝ) • u)

/-- Exact first BBGKY interaction identity for the microscopic GP scaling. There are
`n + 2` particles and the integral on the right is in just one relative particle variable. -/
lemma gpCollision_eq (V : Position → ℝ) (hV : Measurable V) {M : ℝ} (hb : ∀ x, ‖V x‖ ≤ M)
    (S : Config (n + 1) → ℝ) (ψ : Position → Config (n + 1) → ℂ)
    (x y : Position) (hsx : SymmetricSlice (ψ x)) (hsy : SymmetricSlice (ψ y))
    (hx : MemLp (ψ x) 2 volume) (hy : MemLp (ψ y) 2 volume) :
    let W := scaledPair V (n + 2)
    (∫ q, ((potential W S x q - potential W S y q : ℝ) : ℂ) * density ψ x y q) =
      (n + 1 : ℕ) * ∫ z, ((W (x - z) - W (y - z) : ℝ) : ℂ) * twoParticleDiagonal ψ x y z := by
  let W := scaledPair V (n + 2)
  have hm : Measurable W := measurable_const.mul
    (hV.comp ((continuous_id.const_smul (((n + 2 : ℕ) : ℝ))).measurable))
  have hW (u : Position) : ‖W u‖ ≤ ‖((n + 2 : ℕ) : ℝ) ^ 2‖ * M := by
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  change (∫ q, ((potential W S x q - potential W S y q : ℝ) : ℂ) * density ψ x y q) = _
  rw [partialTrace_commutator W hm hW S ψ x y hsx hsy hx hy 0]
  congr 1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Position) 0
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Position) 0).symm e
  let f := term W ψ x y 0
  have hi := (h.integrable_comp_emb e.symm.measurableEmbedding).mpr
    (integrable_term hm hW hx hy 0)
  change (∫ q, f q) = _
  rw [← h.integral_comp' f]
  refine (integral_prod (fun p => f (e.symm p)) hi).trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change (∫ q : Config n, term W ψ x y 0 (Fin.insertNth 0 z q)) = _
  simp only [Fin.insertNth_zero, term, Fin.cons_zero, cast_eq, integral_const_mul,
    twoParticleDiagonal]
  rfl

/-- The first collision identity for square-integrable microscopic states with Bose
symmetry almost everywhere. All slice integrability follows from the full-space norm. -/
lemma gpCollision_ae (V : Position → ℝ) (hV : Measurable V) {M : ℝ} (hb : ∀ z, ‖V z‖ ≤ M)
    (S : Config (n + 1) → ℝ) (ψ : Position → Config (n + 1) → ℂ)
    (hψ : MemLp (Function.uncurry ψ) 2 volume)
    (hs : ∀ e : Equiv.Perm (Fin (n + 1)), ∀ᵐ p : Position × Config (n + 1),
      ψ p.1 (p.2 ∘ e) = ψ p.1 p.2) :
    let W := scaledPair V (n + 2)
    ∀ᵐ x, ∀ᵐ y, (∫ q, ((potential W S x q - potential W S y q : ℝ) : ℂ) * density ψ x y q) =
      (n + 1 : ℕ) * ∫ z, ((W (x - z) - W (y - z) : ℝ) : ℂ) * twoParticleDiagonal ψ x y z := by
  have hsym : ∀ᵐ x, SymmetricSlice (ψ x) :=
    ae_all_iff.mpr fun e => Measure.ae_ae_of_ae_prod (hs e)
  have hLp : ∀ᵐ x, MemLp (ψ x) 2 volume := by
    filter_upwards [hψ.aestronglyMeasurable.prodMk_left, hψ.norm.integrable_sq.prod_right_ae]
      with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  filter_upwards [hsym, hLp] with x hsx hx
  filter_upwards [hsym, hLp] with y hsy hy
  exact gpCollision_eq V hV hb S ψ x y hsx hsy hx hy

/-! ## B. Repulsive pair energy -/

/-- Expected interaction energy of an ordered pair in a microscopic wave function. -/
def pairEnergy (W : Position → ℝ) (ψ : Config n → ℂ) (i j : Fin n) : ℝ :=
  ∫ q, W (q i - q j) * ‖ψ q‖ ^ 2

private lemma pairEnergy_eq (W : Position → ℝ) {ψ : Config n → ℂ} (hs : SymmetricSlice ψ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    pairEnergy W ψ i j = pairEnergy W ψ k l := by
  let f : Bool → Fin n := fun b => if b then i else j
  let g : Bool → Fin n := fun b => if b then k else l
  have hf : Function.Injective f := by
    rintro (_ | _) (_ | _) h <;> simp_all [f, Ne.symm hij]
  have hg : Function.Injective g := by
    rintro (_ | _) (_ | _) h <;> simp_all [g, Ne.symm hkl]
  obtain ⟨σ, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hi : σ i = k := by simpa [f, g] using he true
  have hj : σ j = l := by simpa [f, g] using he false
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Position) σ.symm
  have hF (q : Config n) : F q = q ∘ σ := by
    funext a
    change (Equiv.piCongrLeft (fun _ : Fin n => Position) σ.symm q) a = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  unfold pairEnergy
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin n => Position) σ.symm).integral_comp'
    (fun q : Config n => W (q i - q j) * ‖ψ q‖ ^ 2)]
  apply integral_congr_ae
  filter_upwards [hs σ] with q hq
  change W (F q i - F q j) * ‖ψ (F q)‖ ^ 2 = _
  simp [hF, hq, hi, hj, Function.comp_apply]

/-- Total expected pair interaction, with the factor one half for ordered pairs. -/
def interactionEnergy (W : Position → ℝ) (ψ : Config n → ℂ) : ℝ :=
  (∑ k, ∑ l ∈ Finset.univ.erase k, pairEnergy W ψ k l) / 2

/-- In a Bose-symmetric microscopic state each tagged pair carries the same interaction energy. -/
lemma interactionEnergy_eq (W : Position → ℝ) {ψ : Config n → ℂ} (hs : SymmetricSlice ψ)
    {i j : Fin n} (hij : i ≠ j) : interactionEnergy W ψ =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * pairEnergy W ψ i j / 2 := by
  unfold interactionEnergy
  congr 1
  calc
    _ = ∑ k : Fin n, ∑ _l ∈ Finset.univ.erase k, pairEnergy W ψ i j := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => ?_
      exact pairEnergy_eq W hs (Ne.symm (Finset.mem_erase.mp hl).1) hij
    _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul, mul_assoc]

/-- A microscopic energy bound `C N` with nonnegative kinetic energy bounds the expected
GP potential of each tagged pair by `2C/(N-1)`. -/
lemma tagged_pair_bound {V : Position → ℝ} {ψ : Config n → ℂ} (hs : SymmetricSlice ψ)
    {K C : ℝ} (hK : 0 ≤ K) (hE : K + interactionEnergy (scaledPair V n) ψ ≤ C * n)
    {i j : Fin n} (hij : i ≠ j) :
    pairEnergy (scaledPair V n) ψ i j ≤ 2 * C / ((n - 1 : ℕ) : ℝ) := by
  have hn : 1 < n := by
    by_contra! hh
    have : i.val = j.val := by omega
    exact hij (Fin.ext this)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rw [interactionEnergy_eq _ hs hij] at hE
  rw [le_div_iff₀ hp, ← mul_le_mul_iff_right₀ hn']
  linarith

/-- If the unscaled repulsion is at least `v₀ > 0` on a core, a tagged pair
occupies that core at the GP length scale with probability of order `N⁻³`
under an extensive energy bound. The initial state need not be factorized. -/
lemma close_pair_mass_le {V : Position → ℝ} (hV : Measurable V) (hpos : ∀ z, 0 ≤ V z)
    {M r v₀ : ℝ} (hb : ∀ z, ‖V z‖ ≤ M) (hv : 0 < v₀) (hcore : ∀ z, ‖z‖ ≤ r → v₀ ≤ V z)
    {ψ : Config n → ℂ} (hψ : MemLp ψ 2 volume) (hs : SymmetricSlice ψ)
    {K C : ℝ} (hK : 0 ≤ K) (hE : K + interactionEnergy (scaledPair V n) ψ ≤ C * n)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ q in {q : Config n | ‖(n : ℝ) • (q i - q j)‖ ≤ r}, ‖ψ q‖ ^ 2) ≤
      (2 * C / ((n - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 2 * v₀) := by
  let s := {q : Config n | ‖(n : ℝ) • (q i - q j)‖ ≤ r}
  have hq : Measurable (fun q : Config n => (n : ℝ) • (q i - q j)) :=
    ((continuous_apply i).sub (continuous_apply j) |>.const_smul (n : ℝ)).measurable
  have hm : MeasurableSet s := measurableSet_le hq.norm measurable_const
  have hi := hψ.norm.integrable_sq
  have hpair : Integrable (fun q => scaledPair V n (q i - q j) * ‖ψ q‖ ^ 2) :=
    hi.bdd_mul (measurable_const.mul (hV.comp hq)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
  have h := tagged_pair_bound hs hK hE hij
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hn) hv), mul_comm, ← integral_const_mul]
  apply le_trans _ h
  change (∫ q in s, _) ≤ _
  rw [← integral_indicator hm]
  apply integral_mono_ae (((hi.const_mul _).indicator hm)) hpair
  apply Filter.Eventually.of_forall
  intro q
  by_cases hq' : q ∈ s
  · rw [Set.indicator_of_mem hq']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcore _ hq') (sq_nonneg _))
      (sq_nonneg _)
  · rw [Set.indicator_of_notMem hq']
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hpos _)) (sq_nonneg _)

end ColdAtoms.MicroscopicCollision
