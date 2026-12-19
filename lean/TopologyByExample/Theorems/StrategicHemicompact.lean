/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactTests
public import TopologyByExample.Theorems.Paracompactness
public import TopologyByExample.Theorems.TelgarskyMenger
import all TopologyByExample.Theorems.CoverGames
import all TopologyByExample.Theorems.CompactIdealLayers
import all TopologyByExample.Theorems.LeafBundle027
import Mathlib.Tactic.TypeStar

/-!
# Hemicompactness from the strategic k-Menger game

For any finite history, intersect the closures of the unions of the responses
to all possible next covers. In a paracompact space these intersections are
compact. When their complements are Lindelöf we can retain countably many
histories that give a cofinal family of compact sets.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.CoverGames

open SatE CompactTests

variable {X : Type*} [TopologicalSpace X]

private def compactKernel (F : (ℕ → Set (Set X)) → ℕ → Set (Set X))
    (p : ℕ → Set (Set X)) (n : ℕ) : Set X :=
  ⋂ U : {U : Set (Set X) // Legal .compact U}, closure (resp F p n U.val)

private theorem isCompact_kernel [ParacompactSpace X]
    {F : (ℕ → Set (Set X)) → ℕ → Set (Set X)}
    (hw : ∀ U : ℕ → Set (Set X), (∀ n, Legal .compact (U n)) →
      ∀ n, F U n ⊆ U n ∧ (F U n).Finite)
    {p : ℕ → Set (Set X)} {n : ℕ} (hp : ∀ i < n, Legal .compact (p i)) :
    IsCompact (compactKernel F p n) := by
  classical
  have hclosed : IsClosed (compactKernel F p n) := isClosed_iInter fun _ ↦ isClosed_closure
  refine isCompact_of_finite_subcover fun U ho hc ↦ ?_
  obtain ⟨V, hv, hcov, hlf, hsub⟩ := precise_refinement_set hclosed U ho hc
  let hits (W : Set X) := {i | (V i ∩ W).Nonempty}
  let 𝒰 := {W : Set X | IsOpen W ∧ (hits W).Finite}
  have hpoint : Legal .point 𝒰 := by
    refine ⟨⟨∅, isOpen_empty, by simp [hits]⟩, fun _ h ↦ h.1, fun h ↦ (h rfl).elim, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨W, hx, hw⟩ := hlf x
    refine ⟨interior W, ⟨isOpen_interior, hw.subset ?_⟩,
      singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx)⟩
    exact fun _ hi ↦ hi.mono (inter_subset_inter_right _ interior_subset)
  have he : ∃ B ⊆ 𝒰, B.Finite ∧ compactKernel F p n ⊆ closure (⋃₀ B) := by
    by_cases h : univ ∈ unions 𝒰
    · obtain ⟨B, hb, hf, he⟩ := h
      exact ⟨B, hb, hf, by rw [he, closure_univ]; exact subset_univ _⟩
    have hl := unions_legal (k := .compact) (fun _ hs ↦ hs) hpoint h
    have hu (i : ℕ) : Legal .compact (extend p n (unions 𝒰) i) := by
      rcases lt_or_ge i n with hi | hi
      · rw [extend_of_lt hi]
        exact hp i hi
      rw [extend_of_le hi]
      exact hl
    obtain ⟨hr, hfin⟩ := hw _ hu n
    rw [extend_of_le le_rfl] at hr
    obtain ⟨B, hb, hf, hs⟩ := flatten_finite hr hfin
    exact ⟨B, hb, hf, fun _ hx ↦ closure_mono hs (mem_iInter.mp hx ⟨_, hl⟩)⟩
  obtain ⟨B, hb, hf, hcl⟩ := he
  have hfin := hf.biUnion (t := hits) fun _ hw ↦ (hb hw).2
  refine ⟨hfin.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨y, hy, W, hw, hyw⟩ := mem_closure_iff.mp (hcl hx) _ (hv i) hi
  exact mem_iUnion₂.mpr ⟨i, hfin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨W, hw, y, hy, hyw⟩),
    hsub i hi⟩

variable [CountablyParacompactSpace X]

private theorem hemi_of_open_lindelof (h : Wins .compact .fin .history X)
    (hl : ∀ S : Set X, IsOpen S → IsLindelof S) : Hemicompact X := by
  have : LindelofSpace X := menger_lindelof (point_of_finite_choices (k := .compact)
    (fun _ hs ↦ hs) (fun _ ↦ isCompact_singleton) (fun _ ↦ trivial) h.selection)
  have : ParacompactSpace X := paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace
  obtain ⟨F, hF, hw⟩ := h.out
  have hk {p n} (hp : ∀ i < n, Legal .compact (p i)) : IsCompact (compactKernel F p n) :=
    isCompact_kernel (fun U hu ↦ (hw U hu).1) hp
  let D := {U : Set (Set X) // Legal .compact U}
  rcases isEmpty_or_nonempty D with hd | hd
  · have he : compactKernel F (fun _ ↦ ∅) 0 = univ :=
      eq_univ_of_forall (fun _ ↦ mem_iInter.mpr (fun U ↦ isEmptyElim (α := D) U))
    have hu : IsCompact (univ : Set X) := he ▸ hk (p := fun _ ↦ ∅) (n := 0) (by simp)
    exact ⟨fun _ ↦ univ, fun _ ↦ hu, fun _ _ ↦ ⟨0, subset_univ _⟩⟩
  have hc (p : ℕ → Set (Set X)) (n : ℕ) :
      ∃ e : ℕ → Set (Set X), (∀ k, Legal .compact (e k)) ∧
        (compactKernel F p n)ᶜ ⊆ ⋃ k, (closure (resp F p n (e k)))ᶜ := by
    have hclosed : IsClosed (compactKernel F p n) := isClosed_iInter fun _ ↦ isClosed_closure
    obtain ⟨f, hf⟩ := (hl _ hclosed.isOpen_compl).indexed_countable_subcover
      (fun U : D ↦ (closure (resp F p n U.val))ᶜ)
      (fun _ ↦ isClosed_closure.isOpen_compl) (by rw [compactKernel, compl_iInter])
    exact ⟨fun k ↦ (f k).val, fun k ↦ (f k).property, hf⟩
  choose c legal miss using hc
  let K (s : List ℕ) := compactKernel F (node c s) s.length
  obtain ⟨a, ha⟩ := exists_surjective_nat (List ℕ)
  refine ⟨K ∘ a, fun n ↦ hk (legal_node legal (a n)), fun C hC ↦ ?_⟩
  by_contra! hn
  have outside (s : List ℕ) : ∃ x ∈ C, x ∉ K s := by
    obtain ⟨n, rfl⟩ := ha s
    exact not_subset.mp (hn n)
  choose x hx hout using outside
  choose g hg using fun s ↦ mem_iUnion.mp (miss (node c s) s.length (hout s))
  have hp (n : ℕ) : Legal .compact (play c g n) := by
    rw [play_def]
    exact legal _ _ _
  obtain ⟨u, hu, hcu⟩ := (hw (play c g) hp).2 C hC
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu
  have hmiss := hg (path g n)
  rw [length_path] at hmiss
  rw [response_play (fun U V n he ↦ hF U V n he) g n,
    play_def (c := c) (g := g) (n := n)] at hn
  exact hmiss (subset_closure ⟨u, hn, hcu (hx _)⟩)

/-- A countably paracompact hereditarily Lindelöf strategically k-Menger
space is hemicompact. -/
theorem hemi_of_hL_strategicallyKMenger [HereditarilyLindelofSpace X]
    (h : Wins .compact .fin .history X) : Hemicompact X :=
  hemi_of_open_lindelof h fun S _ ↦ HereditarilyLindelofSpace.isLindelof S

end TopologyByExample.CoverGames
