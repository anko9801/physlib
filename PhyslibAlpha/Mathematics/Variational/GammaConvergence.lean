/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Sequential Γ-convergence and convergence of minimizers

Γ-limits of equi-coercive functionals carry their minimum values and minimizers.

## i. Overview

A sequence of functionals `F n : X → EReal` Γ-converges to `G` when every convergent
sequence obeys the liminf inequality and every point has a recovery sequence. This is the
notion that turns approximate variational problems (truncated domains, regularized
interactions, large-`N` limits) into the limiting one. The fundamental theorem says that
limits of almost minimizers minimize `G`, and that the minimum values converge. With
equi-coercivity the limit problem has a minimizer and no convergence assumption on the
almost minimizers is needed.

## ii. Key results

- `SeqGammaTendsto` : sequential Γ-convergence of a sequence of functionals.
- `SeqGammaTendsto.le_liminf_comp` : the liminf inequality along any strictly increasing
  subsequence.
- `SeqGammaTendsto.isMinOn_of_tendsto` : a limit of almost minimizers is a minimizer.
- `SeqGammaTendsto.exists_isMinOn` : under equi-coercivity the Γ-limit has a minimizer and
  the almost-minimal energies converge to its minimum.

## iii. Table of contents

- A. Definitions
- B. Subsequences
- C. Almost minimizers
- D. Equi-coercive families

## iv. References

- G. Dal Maso, *An Introduction to Γ-Convergence*, Birkhäuser (1993), Ch. 7.
- A. Braides, *Γ-convergence for Beginners*, Oxford University Press (2002), Ch. 1.
-/

@[expose] public noncomputable section

namespace GammaConvergence

open Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-! ## A. Definitions -/

/-- Sequential Γ-convergence of `F n` to `G`: the liminf inequality along every convergent
sequence, and a recovery sequence at every point. -/
structure SeqGammaTendsto (F : ℕ → X → EReal) (G : X → EReal) : Prop where
  /-- The liminf inequality. -/
  le_liminf : ∀ x (u : ℕ → X), Tendsto u atTop (𝓝 x) → G x ≤ liminf (fun n => F n (u n)) atTop
  /-- Every point has a recovery sequence. -/
  exists_recovery : ∀ x, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
    limsup (fun n => F n (u n)) atTop ≤ G x

/-- `x n` minimizes `F n` up to an error `ε n` that tends to zero. -/
def IsAlmostMinimizing (F : ℕ → X → EReal) (x : ℕ → X) (ε : ℕ → ℝ) : Prop :=
  Tendsto ε atTop (𝓝 0) ∧ ∀ n y, F n (x n) ≤ F n y + ε n

/-- Equi-coercivity: every sublevel set, uniformly in `n`, lies in one sequentially
compact set. -/
def EquiCoercive (F : ℕ → X → EReal) : Prop :=
  ∀ C : ℝ, ∃ K : Set X, IsSeqCompact K ∧ ∀ n x, F n x ≤ C → x ∈ K

/-! ## B. Subsequences -/

/-- The first index at which a strictly increasing sequence reaches `n`. -/
def firstReach {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) : ℕ :=
  Nat.find (⟨n, hφ.id_le n⟩ : ∃ k, n ≤ φ k)

lemma le_firstReach {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) : n ≤ φ (firstReach hφ n) :=
  Nat.find_spec (⟨n, hφ.id_le n⟩ : ∃ k, n ≤ φ k)

lemma firstReach_apply {φ : ℕ → ℕ} (hφ : StrictMono φ) (j : ℕ) : firstReach hφ (φ j) = j :=
  le_antisymm (Nat.find_min' _ le_rfl) (hφ.le_iff_le.1 (le_firstReach hφ (φ j)))

lemma tendsto_firstReach {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (firstReach hφ) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨φ M + 1, fun n hn => ?_⟩
  by_contra h
  have := hφ (not_le.1 h)
  have := le_firstReach hφ n
  omega

/-- The liminf inequality holds along every strictly increasing subsequence. -/
lemma SeqGammaTendsto.le_liminf_comp {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : X} {v : ℕ → X}
    (hv : Tendsto v atTop (𝓝 x)) : G x ≤ liminf (fun k => F (φ k) (v k)) atTop := by
  set w : ℕ → X := fun n => v (firstReach hφ n)
  have hw : Tendsto w atTop (𝓝 x) := hv.comp (tendsto_firstReach hφ)
  calc G x ≤ liminf (fun n => F n (w n)) atTop := hF.le_liminf x w hw
    _ ≤ liminf ((fun n => F n (w n)) ∘ φ) atTop := hφ.tendsto_atTop.liminf_le_liminf_comp
    _ = liminf (fun k => F (φ k) (v k)) atTop := by
      simp [w, Function.comp_def, firstReach_apply]

/-! ## C. Almost minimizers -/

/-- Almost minimizers have energies asymptotically below the Γ-limit at every point. -/
lemma SeqGammaTendsto.limsup_le {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) {x : ℕ → X} {ε : ℕ → ℝ} (hx : IsAlmostMinimizing F x ε)
    (y : X) : limsup (fun n => F n (x n)) atTop ≤ G y := by
  obtain ⟨u, -, hu⟩ := hF.exists_recovery y
  have hε : limsup (fun n => (ε n : EReal)) atTop = 0 :=
    ((continuous_coe_real_ereal.tendsto 0).comp hx.1).limsup_eq
  calc limsup (fun n => F n (x n)) atTop
      ≤ limsup (fun n => F n (u n) + ε n) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => hx.2 n (u n))
    _ ≤ limsup (fun n => F n (u n)) atTop + limsup (fun n => (ε n : EReal)) atTop :=
        EReal.limsup_add_le (.inr (by simp [hε])) (.inr (by simp [hε]))
    _ ≤ G y := by simpa [hε] using hu

/-- The fundamental theorem of Γ-convergence: a limit of a subsequence of almost
minimizers minimizes the Γ-limit, and the almost-minimal energies along the subsequence
converge to its minimum. -/
theorem SeqGammaTendsto.isMinOn_of_tendsto {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) {x : ℕ → X} {ε : ℕ → ℝ} (hx : IsAlmostMinimizing F x ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : X} (ha : Tendsto (x ∘ φ) atTop (𝓝 a)) :
    IsMinOn G Set.univ a ∧ Tendsto (fun k => F (φ k) (x (φ k))) atTop (𝓝 (G a)) := by
  have hinf : G a ≤ liminf (fun k => F (φ k) (x (φ k))) atTop := hF.le_liminf_comp hφ ha
  have hsup : ∀ y, limsup (fun k => F (φ k) (x (φ k))) atTop ≤ G y := fun y =>
    (hφ.tendsto_atTop.limsup_comp_le_limsup (u := fun n => F n (x n))).trans
      (hF.limsup_le hx y)
  refine ⟨fun y _ => hinf.trans ((liminf_le_limsup (f := atTop)).trans (hsup y)), ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le hinf (hsup a)

/-! ## D. Equi-coercive families -/

/-- Almost minimizers of an equi-coercive family whose Γ-limit is somewhere finite have a
convergent subsequence. -/
lemma SeqGammaTendsto.exists_subseq_tendsto {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) (hc : EquiCoercive F) {x : ℕ → X} {ε : ℕ → ℝ}
    (hx : IsAlmostMinimizing F x ε) {y : X} (hy : G y ≠ ⊤) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨C, hC, -⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.2 hy)
  obtain ⟨K, hK, hFK⟩ := hc C
  have hev : ∀ᶠ n in atTop, F n (x n) < C :=
    eventually_lt_of_limsup_lt ((hF.limsup_le hx y).trans_lt hC)
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    hK.subseq_of_frequently_in (hev.mono fun n hn => hFK n (x n) hn.le).frequently
  exact ⟨a, φ, hφ, ha⟩

/-- Along any sequence, the liminf of the energies of an equi-coercive family is at least
the infimum of the Γ-limit. -/
lemma SeqGammaTendsto.iInf_le_liminf {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) (hc : EquiCoercive F) (x : ℕ → X) : ⨅ y, G y ≤ liminf (fun n => F n (x n)) atTop := by
  by_contra hlt
  obtain ⟨c, hc₁, hc₂⟩ := EReal.exists_between_coe_real (not_le.1 hlt)
  obtain ⟨K, hK, hFK⟩ := hc c
  obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hc₁))
  obtain ⟨a, -, φ, hφ, ha⟩ := hK fun k => hFK _ _ (hψc k).le
  have h₁ := hF.le_liminf_comp (hψ.comp hφ) ha
  have h₂ : liminf (fun k => F (ψ (φ k)) (x (ψ (φ k)))) atTop ≤ c :=
    liminf_le_of_frequently_le (Frequently.of_forall fun k => (hψc (φ k)).le)
  exact (not_le.2 hc₂) ((iInf_le G a).trans (h₁.trans h₂))

/-- For an equi-coercive family, the Γ-limit attains its infimum (when it is somewhere
finite) and the almost-minimal energies converge to that minimum. -/
theorem SeqGammaTendsto.exists_isMinOn {F : ℕ → X → EReal} {G : X → EReal}
    (hF : SeqGammaTendsto F G) (hc : EquiCoercive F) {x : ℕ → X} {ε : ℕ → ℝ}
    (hx : IsAlmostMinimizing F x ε) {y : X} (hy : G y ≠ ⊤) :
    (∃ a, IsMinOn G Set.univ a) ∧
      Tendsto (fun n => F n (x n)) atTop (𝓝 (⨅ y, G y)) := by
  obtain ⟨a, φ, hφ, ha⟩ := hF.exists_subseq_tendsto hc hx hy
  refine ⟨⟨a, (hF.isMinOn_of_tendsto hx hφ ha).1⟩, ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le (hF.iInf_le_liminf hc x) ?_
  exact le_iInf fun y => hF.limsup_le hx y

end GammaConvergence
