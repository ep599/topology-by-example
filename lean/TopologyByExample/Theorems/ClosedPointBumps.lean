/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CoreCompactClosedPoints
public import TopologyByExample.Theorems.GridProperties
import TopologyByExample.Theorems.ParacompactClosedPoints
import TopologyByExample.Theorems.TinyBundle010
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.TypeStar

/-!
# Bump functions around closed points of pseudonormal spaces

Compact closed neighbourhoods let us construct a continuous bump at any closed
point. A countably infinite closed discrete set admits a locally finite open
expansion, so scaled bumps would contradict pseudocompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology

namespace TopologyByExample.PseudonormalSpace

variable {X : Type*} [TopologicalSpace X] [PseudonormalSpace X]

/-- In a compact T₀ space, separation at closed points suffices for normality. -/
theorem normal_of_compact_t0 [T0Space X] [CompactSpace X] : NormalSpace X := by
  constructor
  intro s t hs ht hd
  refine separatedNhds_of_paracompact hs fun x hx ↦ ?_
  obtain ⟨y, hy, hc⟩ := closedPoint_of_compact_closure_singleton x isClosed_closure.isCompact
  have hys := closure_minimal (singleton_subset_iff.mpr hx) hs hy
  obtain ⟨U, V, hu, hv, hyu, htv, hd'⟩ :=
    out (countable_singleton y) hc ht (hd.mono_left (singleton_subset_iff.mpr hys))
  exact ⟨U, V, hu, hv, singleton_subset_iff.mpr
    ((specializes_iff_mem_closure.mpr hy).mem_open hu (hyu rfl)), htv, hd'⟩

/-- Countably many closed discrete points admit a locally finite open expansion. -/
private theorem expand {x : ℕ → X} (he : Function.Injective x)
    (hc : ∀ s ⊆ range x, IsClosed s) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, x n ∈ U n) ∧ LocallyFinite U := by
  have hs (n : ℕ) := out (countable_singleton (x n))
    (hc _ (singleton_subset_iff.mpr (mem_range_self n))) (hc (range x \ {x n}) sdiff_subset)
    (disjoint_singleton_left.mpr fun h ↦ h.2 rfl)
  choose V W hv hw hx hy hd using hs
  let A (n : ℕ) := V n ∩ ⋂ i ∈ Finset.range n, W i
  have ha (n) : IsOpen (A n) :=
    (hv n).inter (isOpen_biInter_finset fun i _ ↦ hw i)
  have hxa (n) : x n ∈ A n := by
    refine ⟨hx n rfl, mem_iInter₂.mpr fun i hi ↦ hy i ⟨mem_range_self n, ?_⟩⟩
    exact fun h ↦ (Finset.mem_range.mp hi).ne (he h).symm
  have hsep {n m : ℕ} (h : n < m) : Disjoint (A n) (A m) := by
    refine (hd n).mono inter_subset_left ?_
    exact fun _ hp ↦ mem_iInter₂.mp hp.2 n (Finset.mem_range.mpr h)
  have hsub : range x ⊆ ⋃ n, A n := range_subset_iff.mpr fun n ↦ mem_iUnion.mpr ⟨n, hxa n⟩
  obtain ⟨G, H, hg, hh, hxg, hyh, hdis⟩ := out (countable_range x) (hc _ Subset.rfl)
    (isOpen_iUnion ha).isClosed_compl (disjoint_compl_right.mono_left hsub)
  refine ⟨fun n ↦ A n ∩ G, fun n ↦ (ha n).inter hg,
    fun n ↦ ⟨hxa n, hxg (mem_range_self n)⟩, fun p ↦ ?_⟩
  by_cases hp : p ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    refine ⟨A n, (ha n).mem_nhds hn, (finite_singleton n).subset ?_⟩
    rintro m ⟨z, ⟨hz, _⟩, hzn⟩
    exact le_antisymm (le_of_not_gt fun h ↦ disjoint_left.mp (hsep h) hzn hz)
      (le_of_not_gt fun h ↦ disjoint_left.mp (hsep h) hz hzn)
  · refine ⟨H, hh.mem_nhds (hyh hp), finite_empty.subset ?_⟩
    rintro m ⟨z, ⟨_, hz⟩, hzh⟩
    exact (disjoint_left.mp hdis hz hzh).elim

variable [T0Space X]

/-- A compact closed neighbourhood of a closed point permits a bump inside
any specified open neighbourhood of that point. -/
theorem bump_of_compact_closed_nhds {x : X} (hx : IsClosed ({x} : Set X))
    {K : Set X} (hc : IsCompact K) (hk : IsClosed K) (hn : K ∈ 𝓝 x)
    {U : Set X} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ f : C(X, ℝ), (∀ y, 0 ≤ f y) ∧ Function.support f ⊆ U ∧ f x = 1 := by
  classical
  have : PseudonormalSpace K := of_isClosedEmbedding hk.isClosedEmbedding_subtypeVal
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have : NormalSpace K := normal_of_compact_t0
  let V := U ∩ interior K
  have hv : IsOpen V := ho.inter isOpen_interior
  have hxv : x ∈ V := ⟨hu, mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨g, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    (hv.isClosed_compl.preimage (continuous_subtypeVal (p := (· ∈ K))))
    (hx.preimage continuous_subtypeVal)
    (Disjoint.preimage Subtype.val
      (disjoint_singleton_right.mpr fun h ↦ h hxv : Disjoint Vᶜ {x}))
  let f (y : X) := if hy : y ∈ K then g ⟨y, hy⟩ else 0
  have h0 (y : X) (hy : y ∉ V) : f y = 0 := by
    unfold f
    split
    · exact hzero hy
    rfl
  have hf : Continuous f := by
    have hcov : K ∪ Vᶜ = univ := eq_univ_of_forall fun y ↦
      or_iff_not_imp_right.mpr fun h ↦ interior_subset (not_not.mp h).2
    rw [← continuousOn_univ, ← hcov, continuousOn_union_iff_of_isClosed hk hv.isClosed_compl]
    refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_, continuousOn_const.congr h0⟩
    refine g.continuous.congr fun y ↦ ?_
    change g y = f y
    unfold f
    rw [dite_eq_left y.property]
  refine ⟨⟨f, hf⟩, fun y ↦ ?_, ?_, (dite_eq_left (mem_of_mem_nhds hn)).trans (hone rfl)⟩
  · change 0 ≤ f y
    unfold f
    split
    · exact (hb _).1
    exact le_rfl
  · intro y hy
    exact by_contra fun h ↦ hy (h0 y (fun h' ↦ h h'.1))

variable [PseudocompactSpace X]

/-- Only closed points need to have compact closed neighbourhoods for this
limit point compactness test. -/
theorem limitPointCompact_of_closed_nhds
    (h : ∀ x : X, IsClosed ({x} : Set X) → ∃ K ∈ 𝓝 x, IsCompact K ∧ IsClosed K) :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
  classical
  intro s hs
  by_contra hno
  let e := hs.natEmbedding s
  let x (n) := (e n).val
  have he : Function.Injective x := Subtype.val_injective.comp e.injective
  have hc (t : Set X) (ht : t ⊆ range x) : IsClosed t := by
    have hts : t ⊆ s := ht.trans (range_subset_iff.mpr fun n ↦ (e n).property)
    exact isClosed_iff_accPt.mpr fun y hy ↦ (hno ⟨y, hy.mono (principal_mono.mpr hts)⟩).elim
  obtain ⟨U, ho, hx, hl⟩ := expand he hc
  have bump (n : ℕ) : ∃ f : C(X, ℝ), (∀ y, 0 ≤ f y) ∧ Function.support f ⊆ U n ∧
      f (x n) = 1 := by
    have hcl := hc _ (singleton_subset_iff.mpr (mem_range_self (f := x) n))
    obtain ⟨K, hn, hK, hk⟩ := h _ hcl
    exact bump_of_compact_closed_nhds hcl hK hk hn (ho n) (hx n)
  choose f hpos hsub hone using bump
  let g (n : ℕ) (y : X) := (n : ℝ) * f n y
  have hg (n : ℕ) : Continuous (g n) := continuous_const.mul (f n).continuous
  have hsupp (n : ℕ) : Function.support (g n) ⊆ U n :=
    fun _ hy ↦ hsub n (right_ne_zero_of_mul hy)
  have hlf := hl.subset hsupp
  let F : C(X, ℝ) := ⟨fun y ↦ ∑ᶠ n, g n y, continuous_finsum hg hlf⟩
  obtain ⟨M, hm⟩ := PseudocompactSpace.bddAbove_range F
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : g n (x n) ≤ F (x n) :=
    single_le_finsum n (hlf.point_finite (x n)) fun k ↦
      mul_nonneg (Nat.cast_nonneg k) (hpos k (x n))
  have heq : g n (x n) = n := by simp [g, hone]
  exact hn.not_ge (heq ▸ hle.trans (hm (mem_range_self (x n))))

/-- Core compactness supplies compact closed neighbourhoods at closed points. -/
theorem limitPointCompact_of_coreCompact [CoreCompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
  apply limitPointCompact_of_closed_nhds
  intro x hx
  obtain ⟨W, ho, hw, _, hW⟩ := CoreCompactSpace.exists_isOpen_isCompact_closure_of_closedPoint
    hx isOpen_univ (mem_univ x)
  exact ⟨closure W, mem_of_superset (ho.mem_nhds hw) subset_closure, hW, isClosed_closure⟩

/-- A compact neighbourhood can be shrunk to a compact closed neighbourhood
at any closed point. -/
theorem limitPointCompact_of_weaklyLocallyCompact [WeaklyLocallyCompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
  apply limitPointCompact_of_closed_nhds
  intro x hx
  obtain ⟨K, hk, hn⟩ := exists_compact_mem_nhds x
  obtain ⟨U, V, hu, hv, hxu, hsub, hd⟩ := out (countable_singleton x) hx
    isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left (singleton_subset_iff.mpr
      (mem_interior_iff_mem_nhds.mpr hn)))
  have hck : closure U ⊆ K := by
    apply Subset.trans _ interior_subset
    simpa only [compl_compl] using ((hd.closure_left hv).mono_right hsub).subset_compl_right
  exact ⟨closure U, mem_of_superset (hu.mem_nhds (hxu rfl)) subset_closure,
    hk.of_isClosed_subset isClosed_closure hck, isClosed_closure⟩

end TopologyByExample.PseudonormalSpace
