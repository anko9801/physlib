/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.Basic

/-!
# The essential spectrum and Weyl's theorem

The essential spectrum defined by Weyl sequences, and its invariance under relatively compact
perturbations.

## i. Overview

A Weyl sequence for an operator `T` at `z` is a sequence of unit vectors in the domain of `T`
that converges weakly to zero and satisfies `‖(T - z) uₙ‖ → 0`. The essential spectrum is the
set of `z` admitting a Weyl sequence. For a self-adjoint operator this is the spectrum with the
isolated eigenvalues of finite multiplicity removed (Weyl's criterion); here it is the
definition.

Every point of the essential spectrum lies in the spectrum, and an eigenvalue with an infinite
orthonormal family of eigenvectors lies in the essential spectrum.

**Weyl's theorem.** If `B` is relatively compact with respect to `T` (it maps sequences that are
bounded in the graph norm of `T` and weakly null to norm-null sequences) and `T`-bounded with
relative bound `a < 1`, then `T + B` and `T` have the same essential spectrum. The relative
bound is what lets a Weyl sequence of `T + B` be bounded in the graph norm of `T`.

## ii. Key results

- `LinearPMap.IsWeylSequence` : Weyl sequences.
- `LinearPMap.essentialSpectrum` : the essential spectrum.
- `LinearPMap.essentialSpectrum_subset_spectrum` : the essential spectrum lies in the spectrum.
- `LinearPMap.mem_essentialSpectrum_of_orthonormal` : eigenvalues of infinite multiplicity are
  in the essential spectrum.
- `LinearPMap.essentialSpectrum_add` : **Weyl's theorem**.

## iii. Table of contents

- A. Weyl sequences and the essential spectrum
- B. Relatively bounded and relatively compact perturbations
- C. Weyl's theorem

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Section XIII.4.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 6.4.

-/

@[expose] public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. Weyl sequences and the essential spectrum
-/

/-- A Weyl sequence for `T` at `z`: unit vectors of the domain, converging weakly to zero, with
`‖T uₙ - z uₙ‖ → 0`. -/
structure IsWeylSequence (T : H →ₗ.[ℂ] H) (z : ℂ) (u : ℕ → T.domain) : Prop where
  norm_eq_one : ∀ n, ‖(u n : H)‖ = 1
  weak_tendsto_zero : ∀ v : H, Tendsto (fun n => ⟪v, (u n : H)⟫_ℂ) atTop (𝓝 0)
  tendsto_zero : Tendsto (fun n => ‖T (u n) - z • (u n : H)‖) atTop (𝓝 0)

/-- The essential spectrum of `T`: the points `z` admitting a Weyl sequence. -/
def essentialSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ := {z | ∃ u, T.IsWeylSequence z u}

/-- Every point of the essential spectrum lies in the spectrum: on a Weyl sequence `T - z` has
no positive lower bound. -/
lemma essentialSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) :
    T.essentialSpectrum ⊆ T.spectrum := by
  rintro z ⟨u, hu⟩ hz
  obtain ⟨c, hc, hlow⟩ := T.resolventSet_subset_regularityDomain hz
  have hle : ∀ n, c ≤ ‖T (u n) - z • (u n : H)‖ := fun n => by
    simpa [hu.norm_eq_one n] using hlow (u n)
  exact absurd (ge_of_tendsto' hu.tendsto_zero hle) (not_le.mpr hc)

/-- An orthonormal sequence converges weakly to zero (Bessel's inequality). -/
lemma _root_.Orthonormal.tendsto_inner_zero {e : ℕ → H} (he : Orthonormal ℂ e) (v : H) :
    Tendsto (fun n => ⟪v, e n⟫_ℂ) atTop (𝓝 0) := by
  have hs := (he.inner_products_summable v).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : Tendsto (fun n => √(‖⟪e n, v⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
    simpa using hs.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _), norm_inner_symm] using this

/-- An eigenvalue with an infinite orthonormal family of eigenvectors lies in the essential
spectrum. -/
lemma mem_essentialSpectrum_of_orthonormal {T : H →ₗ.[ℂ] H} {z : ℂ} {e : ℕ → T.domain}
    (he : Orthonormal ℂ (fun n => (e n : H))) (heig : ∀ n, T (e n) = z • (e n : H)) :
    z ∈ T.essentialSpectrum :=
  ⟨e, fun n => he.1 n, he.tendsto_inner_zero, by simp [heig]⟩

/-!
## B. Relatively bounded and relatively compact perturbations
-/

section Perturbation

variable {T B : H →ₗ.[ℂ] H}

/-- `B` is `T`-bounded with relative bounds `a, b`: `‖B x‖ ≤ a ‖T x‖ + b ‖x‖` on `dom T`. -/
def IsRelativelyBounded (T B : H →ₗ.[ℂ] H) (h : T.domain ≤ B.domain) (a b : ℝ) : Prop :=
  ∀ x : T.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖T x‖ + b * ‖(x : H)‖

/-- `B` is `T`-compact: it maps every sequence of the domain of `T` that is bounded in the graph
norm of `T` and converges weakly to zero to a sequence converging to zero in norm. -/
def IsRelativelyCompact (T B : H →ₗ.[ℂ] H) (h : T.domain ≤ B.domain) : Prop :=
  ∀ u : ℕ → T.domain, (∀ n, ‖(u n : H)‖ ≤ 1) → BddAbove (Set.range fun n => ‖T (u n)‖) →
    (∀ v : H, Tendsto (fun n => ⟪v, (u n : H)⟫_ℂ) atTop (𝓝 0)) →
    Tendsto (fun n => ‖B ⟨u n, h (u n).2⟩‖) atTop (𝓝 0)

/-- The vector `x ∈ dom T` regarded as an element of `dom (T + B)`. -/
def toAddDomain (h : T.domain ≤ B.domain) (x : T.domain) : (T + B).domain :=
  ⟨x, x.2, h x.2⟩

lemma add_apply_toAddDomain (h : T.domain ≤ B.domain) (x : T.domain) :
    (T + B) (toAddDomain h x) = T x + B ⟨x, h x.2⟩ := by
  rw [add_apply]
  rfl

/-- Along a Weyl sequence at `z` the operator is bounded: `‖T uₙ‖ ≤ ‖T uₙ - z uₙ‖ + ‖z‖`. -/
lemma IsWeylSequence.bddAbove_norm_apply {S : H →ₗ.[ℂ] H} {z : ℂ} {u : ℕ → S.domain}
    (hu : S.IsWeylSequence z u) : BddAbove (Set.range fun n => ‖S (u n)‖) := by
  obtain ⟨C, hC⟩ := hu.tendsto_zero.bddAbove_range
  refine ⟨C + ‖z‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc ‖S (u n)‖ = ‖(S (u n) - z • (u n : H)) + z • (u n : H)‖ := by rw [sub_add_cancel]
    _ ≤ ‖S (u n) - z • (u n : H)‖ + ‖z • (u n : H)‖ := norm_add_le _ _
    _ ≤ C + ‖z‖ := by
        rw [norm_smul, hu.norm_eq_one, mul_one]
        exact add_le_add_left (hC ⟨n, rfl⟩) _

end Perturbation

/-!
## C. Weyl's theorem
-/

section Weyl

variable {T B : H →ₗ.[ℂ] H} (h : T.domain ≤ B.domain)

/-- A Weyl sequence of `T` is a Weyl sequence of `T + B` when `B` is `T`-compact. -/
lemma IsWeylSequence.add (hB : IsRelativelyCompact T B h) {z : ℂ} {u : ℕ → T.domain}
    (hu : T.IsWeylSequence z u) : (T + B).IsWeylSequence z (toAddDomain h ∘ u) := by
  have hBu := hB u (fun n => (hu.norm_eq_one n).le) hu.bddAbove_norm_apply hu.weak_tendsto_zero
  refine ⟨hu.norm_eq_one, hu.weak_tendsto_zero, ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hu.tendsto_zero.add hBu)
  simp only [Function.comp_apply, add_apply_toAddDomain]
  calc ‖T (u n) + B ⟨u n, h (u n).2⟩ - z • ((toAddDomain h (u n) : H))‖
      = ‖(T (u n) - z • (u n : H)) + B ⟨u n, h (u n).2⟩‖ := by
        congr 1; simp only [toAddDomain]; abel
    _ ≤ _ := norm_add_le _ _

/-- A Weyl sequence of `T + B` is bounded in the graph norm of `T` when `B` is `T`-bounded with
relative bound `a < 1`. -/
lemma IsWeylSequence.bddAbove_of_add {a b : ℝ} (hbd : IsRelativelyBounded T B h a b)
    (ha : a < 1) {z : ℂ} {v : ℕ → (T + B).domain} (hv : (T + B).IsWeylSequence z v) :
    BddAbove (Set.range fun n => ‖T ⟨v n, (v n).2.1⟩‖) := by
  obtain ⟨C, hC⟩ := hv.bddAbove_norm_apply
  refine ⟨(C + b) / (1 - a), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsum : (T + B) (v n) = T ⟨v n, (v n).2.1⟩ + B ⟨v n, h (v n).2.1⟩ := by
    rw [add_apply]
  have hB := hbd ⟨v n, (v n).2.1⟩
  have hnorm : ‖((⟨v n, (v n).2.1⟩ : T.domain) : H)‖ = 1 := hv.norm_eq_one n
  rw [hnorm, mul_one] at hB
  have hTv : ‖T ⟨v n, (v n).2.1⟩‖ ≤ C + a * ‖T ⟨v n, (v n).2.1⟩‖ + b := by
    calc ‖T ⟨v n, (v n).2.1⟩‖ = ‖(T + B) (v n) - B ⟨v n, h (v n).2.1⟩‖ := by
          rw [hsum, add_sub_cancel_right]
      _ ≤ ‖(T + B) (v n)‖ + ‖B ⟨v n, h (v n).2.1⟩‖ := norm_sub_le _ _
      _ ≤ C + (a * ‖T ⟨v n, (v n).2.1⟩‖ + b) := add_le_add (hC ⟨n, rfl⟩) hB
      _ = C + a * ‖T ⟨v n, (v n).2.1⟩‖ + b := by ring
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- A Weyl sequence of `T + B` is a Weyl sequence of `T` when `B` is `T`-compact and `T`-bounded
with relative bound `a < 1`. -/
lemma IsWeylSequence.of_add (hB : IsRelativelyCompact T B h) {a b : ℝ}
    (hbd : IsRelativelyBounded T B h a b) (ha : a < 1) {z : ℂ} {v : ℕ → (T + B).domain}
    (hv : (T + B).IsWeylSequence z v) :
    T.IsWeylSequence z (fun n => ⟨v n, (v n).2.1⟩) := by
  have hBv := hB (fun n => ⟨v n, (v n).2.1⟩) (fun n => (hv.norm_eq_one n).le)
    (hv.bddAbove_of_add h hbd ha) hv.weak_tendsto_zero
  refine ⟨hv.norm_eq_one, hv.weak_tendsto_zero, ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hv.tendsto_zero.add hBv)
  have hsum : (T + B) (v n) = T ⟨v n, (v n).2.1⟩ + B ⟨v n, h (v n).2.1⟩ := by
    rw [add_apply]
  calc ‖T ⟨v n, (v n).2.1⟩ - z • ((v n : (T + B).domain) : H)‖
      = ‖((T + B) (v n) - z • (v n : H)) - B ⟨v n, h (v n).2.1⟩‖ := by
        rw [hsum]; congr 1; abel
    _ ≤ _ := norm_sub_le _ _

/-- **Weyl's theorem.** A perturbation `B` that is `T`-compact and `T`-bounded with relative
bound `a < 1` does not change the essential spectrum. -/
theorem essentialSpectrum_add (hB : IsRelativelyCompact T B h) {a b : ℝ}
    (hbd : IsRelativelyBounded T B h a b) (ha : a < 1) :
    (T + B).essentialSpectrum = T.essentialSpectrum := by
  ext z
  exact ⟨fun ⟨v, hv⟩ => ⟨_, hv.of_add h hB hbd ha⟩, fun ⟨u, hu⟩ => ⟨_, hu.add h hB⟩⟩

end Weyl

end LinearPMap
