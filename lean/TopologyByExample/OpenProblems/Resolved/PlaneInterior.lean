/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.ContinuaAndDimension
public import TopologyByExample.OpenProblems.HoustonAndNadlerContinua
import TopologyByExample.Crosswalk.AssertDecl
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-!
# TBE-OP-0246 and TBE-OP-0004

At a point of a plane continuum maximizing the sum of the coordinates, attach a closed
unit square extending northeast. The original continuum is a retract. To see why the
square preserves nonseparation, work in the open half-plane beyond the supporting line.
Removing the square leaves that half-plane connected, so it still joins all parts of
the complement that could be separated by the square.

Written by OpenAI Codex (GPT-6) under the direction of Evgenii Pavlov (@ep599).
-/

namespace TopologyByExample.OpenProblems.Resolved.PlaneInterior

open Set ContinuaAndDimension HoustonAndNadlerContinua

/-- Any separation after deleting a closed set would have to separate the part of
the open neighbourhood left over after the deletion. -/
private theorem delete_in_open {X : Type*} [TopologicalSpace X] {C D H : Set X}
    (hc : IsPreconnected C) (hd : IsClosed D) (hh : IsOpen H) (hsub : H ⊆ C)
    (hcover : C ∩ D ⊆ H) (hrem : IsConnected (H \ D)) : IsConnected (C \ D) := by
  have h : H \ D ⊆ C \ D := sdiff_subset_sdiff_left hsub
  refine ⟨hrem.1.mono h, ?_⟩
  intro u v hu hv huv hcu hcv
  by_contra hsep
  have hit (a b : Set X) (ha : IsOpen a) (hb : IsOpen b) (hab : C \ D ⊆ a ∪ b)
      (hca : (C \ D ∩ a).Nonempty) (hcb : (C \ D ∩ b).Nonempty)
      (hn : ¬ (C \ D ∩ (a ∩ b)).Nonempty) : (H \ D ∩ a).Nonempty := by
    obtain ⟨x, ⟨hx, hx'⟩, hxa⟩ := hca
    obtain ⟨y, ⟨hy, _⟩, hyb⟩ := hcb
    have cov : C ⊆ (a ∩ Dᶜ) ∪ (b ∪ H) := by
      intro z hz
      by_cases hz' : z ∈ D
      · exact Or.inr (Or.inr (hcover ⟨hz, hz'⟩))
      rcases hab ⟨hz, hz'⟩ with hza | hzb
      · exact Or.inl ⟨hza, hz'⟩
      · exact Or.inr (Or.inl hzb)
    obtain ⟨z, hz, ⟨hza, hz'⟩, hzb | hzH⟩ :=
      hc _ _ (ha.inter hd.isOpen_compl) (hb.union hh) cov
        ⟨x, hx, hxa, hx'⟩ ⟨y, hy, Or.inl hyb⟩
    · exact (hn ⟨z, ⟨hz, hz'⟩, hza, hzb⟩).elim
    · exact ⟨z, ⟨hzH, hz'⟩, hza⟩
  have hwu := hit u v hu hv huv hcu hcv hsep
  have hwv := hit v u hv hu (by rwa [union_comm]) hcv hcu (by rwa [inter_comm v u])
  obtain ⟨z, hz, hz'⟩ := hrem.2 u v hu hv (h.trans huv) hwu hwv
  exact hsep ⟨z, h hz, hz'⟩

private def square (p : ℝ × ℝ) := Icc p (p.1 + 1, p.2 + 1)
private def beyond (p : ℝ × ℝ) := {z : ℝ × ℝ | p.1 + p.2 < z.1 + z.2}

/-- The four convex regions outside the square overlap in a chain from west to
north to east to south. -/
private theorem outside (p : ℝ × ℝ) : IsConnected (beyond p \ square p) := by
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  have hc : Convex ℝ (beyond p) := convex_halfSpace_gt (x + y).isLinear _
  let a := beyond p ∩ {z : ℝ × ℝ | z.1 < p.1}
  let b := beyond p ∩ {z : ℝ × ℝ | p.2 + 1 < z.2}
  let c := beyond p ∩ {z : ℝ × ℝ | p.1 + 1 < z.1}
  let d := beyond p ∩ {z : ℝ × ℝ | z.2 < p.2}
  have ha : Convex ℝ a := hc.inter (convex_halfSpace_lt x.isLinear _)
  have hb : Convex ℝ b := hc.inter (convex_halfSpace_gt y.isLinear _)
  have he : Convex ℝ c := hc.inter (convex_halfSpace_gt x.isLinear _)
  have hd : Convex ℝ d := hc.inter (convex_halfSpace_lt y.isLinear _)
  have hab : (a ∩ b).Nonempty := by
    refine ⟨(p.1 - 1, p.2 + 2), ?_⟩
    simp only [a, b, beyond, mem_inter_iff, mem_ofPred_eq]
    constructor <;> constructor <;> linarith
  have hbc : (b ∩ c).Nonempty := by
    refine ⟨(p.1 + 2, p.2 + 2), ?_⟩
    simp only [b, c, beyond, mem_inter_iff, mem_ofPred_eq]
    constructor <;> constructor <;> linarith
  have hcd : (c ∩ d).Nonempty := by
    refine ⟨(p.1 + 2, p.2 - 1), ?_⟩
    simp only [c, d, beyond, mem_inter_iff, mem_ofPred_eq]
    constructor <;> constructor <;> linarith
  have eq : beyond p \ square p = (a ∪ b) ∪ (c ∪ d) := by
    ext z
    simp only [a, b, c, d, square, mem_sdiff, mem_union, mem_inter_iff,
      mem_ofPred_eq, mem_Icc, Prod.le_def, ← not_le]
    tauto
  rw [eq]
  have mid : ((a ∪ b) ∩ (c ∪ d)).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hbc
    exact ⟨z, Or.inr hz, Or.inl hz'⟩
  exact ⟨mid.mono (inter_subset_left.trans subset_union_left),
    IsPreconnected.union' mid
      (IsPreconnected.union' hab ha.isPreconnected hb.isPreconnected)
      (IsPreconnected.union' hcd he.isPreconnected hd.isPreconnected)⟩

/-- Collapse an attached closed set to its single point of attachment. -/
private theorem retract_fpp {X : Type*} [TopologicalSpace X] {K D : Set X} {p : X}
    (hk : IsClosed K) (hd : IsClosed D) (hp : p ∈ K) (hone : ∀ z ∈ K, z ∈ D → z = p)
    (hf : HasFixedPointProperty ↥(K ∪ D)) : HasFixedPointProperty ↥K := by
  classical
  let g : X → X := fun z ↦ if z ∈ K then z else p
  have hgk : ContinuousOn g K := continuousOn_id.congr fun z hz ↦ ite_eq_left hz
  have hgd : ContinuousOn g D := by
    refine (continuousOn_const (c := p)).congr ?_
    intro z hz
    by_cases hm : z ∈ K
    · exact (ite_eq_left hm).trans (hone z hm hz)
    · exact ite_eq_right hm
  have hg (z : X) : g z ∈ K := by
    by_cases hm : z ∈ K <;> simp [g, hm, hp]
  let i : K → ↥(K ∪ D) := inclusion subset_union_left
  let r : ↥(K ∪ D) → K := fun z ↦ ⟨g z, hg z⟩
  have hr : Continuous r :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hgk.union_of_isClosed hgd hk hd)).subtype_mk _
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hri (z : K) : r (i z) = z := Subtype.ext (ite_eq_left z.property)
  intro f hcont
  obtain ⟨z, hz⟩ := hf (i ∘ f ∘ r) (hi.comp (hcont.comp hr))
  exact ⟨r z, (hri (f (r z))).symm.trans (congrArg r hz)⟩

/-- Bellamy's interior restriction does not change the plane fixed-point problem. -/
public theorem op0246 :
    BellamyNonseparatingPlaneWithInteriorFpp ↔ NonseparatingPlaneContinuumFPP := by
  refine ⟨?_, fun h K hk _ ↦ h K hk⟩
  intro h K hk
  obtain ⟨p, hp, hmax⟩ := hk.1.exists_isMaxOn hk.2.1.1
    (continuous_fst.add continuous_snd).continuousOn
  have hle : p ≤ (p.1 + 1, p.2 + 1) := by
    rw [Prod.le_def]
    constructor <;> dsimp <;> linarith
  have hp' : p ∈ square p := left_mem_Icc.mpr hle
  have hcorner (z : ℝ × ℝ) (hz : z ∈ square p) (hm : z.1 + z.2 ≤ p.1 + p.2) :
      z = p := by
    obtain ⟨h₁, h₂⟩ := Prod.le_def.mp hz.1
    exact Prod.ext (by linarith) (by linarith)
  apply retract_fpp hk.1.isClosed (show IsClosed (square p) from isClosed_Icc) hp
    (fun z hz hz' ↦ hcorner z hz' (hmax hz))
  have hsq : IsConnected (square p) := by
    rw [square, Icc_prod_eq]
    exact (isConnected_Icc (Prod.le_def.mp hle).1).prod (isConnected_Icc (Prod.le_def.mp hle).2)
  apply h
  · refine ⟨hk.1.union isCompact_Icc, hk.2.1.union ⟨p, hp, hp'⟩
      hsq, ?_⟩
    rw [compl_union, ← sdiff_eq]
    apply delete_in_open hk.2.2.2 isClosed_Icc
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)) _ _ (outside p)
    · intro z hz hz'
      exact (not_lt_of_ge (hmax hz')) hz
    · rintro z ⟨hz, hz'⟩
      exact lt_of_not_ge fun hm ↦ hz ((hcorner z hz' hm).symm ▸ hp)
  · let U := Ioo p.1 (p.1 + 1) ×ˢ Ioo p.2 (p.2 + 1)
    have hu : U ⊆ K ∪ square p := by
      rintro z ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact Or.inr ⟨⟨h₁.le, h₃.le⟩, h₂.le, h₄.le⟩
    have hmid : (p.1 + 1/2, p.2 + 1/2) ∈ U := by
      simp only [U, mem_prod, mem_Ioo]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact ⟨_, interior_maximal hu (isOpen_Ioo.prod isOpen_Ioo) hmid⟩

assert_standard_axioms op0246

end TopologyByExample.OpenProblems.Resolved.PlaneInterior
