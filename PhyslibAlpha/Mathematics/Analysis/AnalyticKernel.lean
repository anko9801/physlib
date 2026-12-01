/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Filter.Germ.Basic

/-!
# An analytic kernel vector through a rank change

## i. Overview

A square analytic matrix family in one scalar parameter whose determinant vanishes locally
has an analytic kernel section nonzero at the base point. The rank is allowed to jump.

## ii. Key results

- `Matrix.exists_analytic_kernel` constructs such a section in any finite dimension.

## iii. Table of contents

- A. Analytic germs form a domain
- B. Kernel selection

## iv. References

None.
-/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-! ## A. Analytic germs form a domain -/

/-- Scalar analytic germs at a point, inside the ring of all germs. -/
def AnalyticAt.germRing (p : 𝕜) : Subring (Germ (𝓝 p) 𝕜) where
  carrier := {a | ∃ f : 𝕜 → 𝕜, AnalyticAt 𝕜 f p ∧ Germ.ofFun f = a}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, hf.neg, rfl⟩

instance (p : 𝕜) : NoZeroDivisors (AnalyticAt.germRing p) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩ h
    have he : ∀ᶠ z in 𝓝 p, f z * g z = 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val h : Germ.ofFun (f * g) = Germ.ofFun 0)
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h₀ | hn
    · left; exact Subtype.ext (Germ.coe_eq.mpr h₀)
    · right; apply Subtype.ext; apply Germ.coe_eq.mpr
      apply hg.frequently_zero_iff_eventually_zero.mp
      apply Filter.Eventually.frequently
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, hn] with z hz hne
      exact (mul_eq_zero.mp hz).resolve_left hne

instance (p : 𝕜) : IsDomain (AnalyticAt.germRing p) := NoZeroDivisors.to_isDomain _

/-! ## B. Kernel selection -/

/-- Local analytic selection of a nonvanishing kernel vector for an analytic family of
singular matrices. Neither simplicity of the eigenvalue zero nor constant rank is needed. -/
lemma Matrix.exists_analytic_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {p : 𝕜}
    (A : 𝕜 → Matrix ι ι 𝕜) (ha : ∀ i j, AnalyticAt 𝕜 (fun r => A r i j) p)
    (hs : ∀ᶠ r in 𝓝 p, (A r).det = 0) :
    ∃ v : 𝕜 → ι → 𝕜, AnalyticAt 𝕜 v p ∧ v p ≠ 0 ∧ ∀ᶠ r in 𝓝 p, A r *ᵥ v r = 0 := by
  let S := AnalyticAt.germRing p
  let : IsDomain S := inferInstanceAs (IsDomain (AnalyticAt.germRing p))
  let F : Matrix ι ι (𝕜 → 𝕜) := fun i j r => A r i j
  let G := Germ.coeRingHom (R := 𝕜) (𝓝 p)
  let M : Matrix ι ι S := fun i j => ⟨G (F i j), F i j, ha i j, rfl⟩
  have hdet (r : 𝕜) : F.det r = (A r).det := (Pi.evalRingHom _ r).map_det F
  have hm : M.det = 0 := by
    apply Subtype.ext
    change S.subtype M.det = 0
    rw [RingHom.map_det]
    change (G.mapMatrix F).det = 0
    rw [← G.map_det F]
    exact Germ.coe_eq.mpr (hs.mono fun r h => (hdet r).trans h)
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  choose f hf hfw using fun i => (w i).property
  let v := fun r i => f i r
  have hv : AnalyticAt 𝕜 v p := analyticAt_pi_iff.mpr hf
  have hn : ¬∀ᶠ r in 𝓝 p, v r = 0 := by
    intro h
    apply hw
    funext i
    apply Subtype.ext
    rw [← hfw i]
    exact Germ.coe_eq.mpr (h.mono fun r hr => congrFun hr i)
  have hker (i : ι) : ∀ᶠ r in 𝓝 p, (A r *ᵥ v r) i = 0 := by
    have hmap : (G ∘ f) = S.subtype ∘ w := funext hfw
    have h := G.map_mulVec F f i
    rw [hmap] at h
    change G ((F *ᵥ f) i) = (M.map S.subtype *ᵥ (S.subtype ∘ w)) i at h
    rw [← S.subtype.map_mulVec, he, Pi.zero_apply, map_zero] at h
    filter_upwards [Germ.coe_eq.mp h] with r hr
    exact ((Pi.evalRingHom _ r).map_mulVec F f i).symm.trans hr
  obtain ⟨n, g, hg, hg₀, hvg⟩ := hv.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨g, hg, hg₀, ?_⟩
  have hag : AnalyticAt 𝕜 (fun r => A r *ᵥ g r) p := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact Finset.univ.analyticAt_fun_sum fun j _ => (ha i j).mul (analyticAt_pi_iff.mp hg j)
  apply hag.frequently_zero_iff_eventually_zero.mp
  apply Filter.Eventually.frequently
  have hall : ∀ᶠ r in 𝓝[≠] p, ∀ i, (A r *ᵥ v r) i = 0 :=
    (Filter.eventually_all.mpr hker).filter_mono nhdsWithin_le_nhds
  filter_upwards [hall, hvg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hv hrp
  have heq : A r *ᵥ v r = 0 := funext hr
  rw [hv, Matrix.mulVec_smul] at heq
  exact (smul_eq_zero.mp heq).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hrp))
