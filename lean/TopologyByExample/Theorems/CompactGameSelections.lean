/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactGameBounds
public import TopologyByExample.Theorems.PolishSpacesProperties
public import TopologyByExample.Theorems.PiBases
import all TopologyByExample.Theorems.CompactGameBounds
import all TopologyByExample.Theorems.LeafBundle027
import TopologyByExample.Theorems.SparseTwin081
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.TypeStar

/-!
# Compact neighbourhoods from countable local π-bases and k-cover games

A strategic k-Menger strategy selects a sequence of points eventually
outside each compact set from any sequence of sets none of which is
way below the space. Repeating each member of a countable local π-base
defeats such a choice in pseudoradial and compactly coherent spaces.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology

namespace TopologyByExample.CoverGames

variable {X : Type*} [TopologicalSpace X]

private theorem exists_hard_cover {B : Set X} (hb : ¬ WayBelowOpen B univ) :
    ∃ U : Set (Set X), Legal .compact U ∧ ∀ V ⊆ U, V.Finite → ¬ B ⊆ ⋃₀ V := by
  classical
  have h : ¬ ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → univ ⊆ ⋃₀ U →
      ∃ V ⊆ U, V.Finite ∧ B ⊆ ⋃₀ V := fun h ↦ hb ⟨subset_univ _, h⟩
  push Not at h
  obtain ⟨U, ho, hc, hn⟩ := h
  have hu : univ ∉ unions U := by
    rintro ⟨V, hv, hf, he⟩
    exact hn V hv hf (he.symm ▸ subset_univ _)
  have hp : Legal .point U := by
    refine ⟨?_, ho, fun he ↦ (he rfl).elim, ?_⟩
    · by_contra hne
      exact hu ⟨U, Subset.rfl, by simp [not_nonempty_iff_eq_empty.mp hne],
        eq_univ_of_forall (fun x ↦ hc (mem_univ x))⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu', hx⟩ := hc (mem_univ x)
    exact ⟨u, hu', singleton_subset_iff.mpr hx⟩
  refine ⟨unions U, unions_legal (k := .compact) (fun _ hs ↦ hs) hp hu, fun V hv hf hs ↦ ?_⟩
  obtain ⟨W, hw, hwf, hsub⟩ := flatten_finite hv hf
  exact hn _ hw hwf (hs.trans hsub)

/-- Select a point from each set, eventually escaping every compact subset. -/
theorem escaping_selection (hm : Wins .compact .fin .history X) (B : ℕ → Set X)
    (hb : ∀ n, ¬ WayBelowOpen (B n) univ) :
    ∃ f : ℕ → X, (∀ n, f n ∈ B n) ∧
      ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, f n ∉ K := by
  classical
  choose U hu hn using fun n ↦ exists_hard_cover (hb n)
  obtain ⟨F, he, hw⟩ := hm.out
  let I (n : ℕ) := Fin (n + 1)
  let play (n : ℕ) (i : I n) (a : I n → I n) (j : ℕ) :=
    if h : j < i.val then U (a ⟨j, h.trans i.isLt⟩).val else U n
  have choose_point (n : ℕ) : ∃ x ∈ B n, ∀ (i : I n) (a : I n → I n),
      x ∉ ⋃₀ F (play n i a) i.val := by
    have hs (i : I n) (a : I n → I n) :
        F (play n i a) i.val ⊆ U n ∧ (F (play n i a) i.val).Finite := by
      have hl (j : ℕ) : Legal .compact (play n i a j) := by
        unfold play
        split <;> exact hu _
      obtain ⟨hsub, hf⟩ := (hw _ hl).1 i.val
      exact ⟨by simpa [play] using hsub, hf⟩
    let V := ⋃ i : I n, ⋃ a : I n → I n, F (play n i a) i.val
    have hsub : V ⊆ U n := iUnion_subset fun i ↦ iUnion_subset fun a ↦ (hs i a).1
    have hf : V.Finite := finite_iUnion fun i ↦ finite_iUnion fun a ↦ (hs i a).2
    obtain ⟨x, hx, hm⟩ := not_subset.mp (hn n V hsub hf)
    exact ⟨x, hx, fun i a h ↦ hm (sUnion_mono
      (fun _ hv ↦ mem_iUnion₂.mpr ⟨i, a, hv⟩) h)⟩
  choose f hf ha using choose_point
  refine ⟨f, hf, fun K hk ↦ ?_⟩
  by_contra hn'
  obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, f n ∈ K from hn')
  obtain ⟨V, hv, hkv⟩ := (hw (U ∘ φ) fun _ ↦ hu _).2 K hk
  obtain ⟨m, hm⟩ := mem_iUnion.mp hv
  let i : I (φ m) := ⟨m, Nat.lt_succ_of_le (hφ.id_le m)⟩
  let a : I (φ m) → I (φ m) := fun j ↦
    ⟨min (φ j.val) (φ m), Nat.lt_succ_of_le (min_le_right ..)⟩
  have eq : F (U ∘ φ) m = F (play (φ m) i a) m := by
    apply he
    intro j hj
    rcases (show j ≤ m from hj).eq_or_lt with rfl | hj
    · simp [play, i]
    simp [play, i, hj, a, min_eq_left (hφ.monotone hj.le)]
  exact ha (φ m) i a (mem_sUnion.mpr ⟨V, eq ▸ hm, hkv (hmem m)⟩)

open Sapirovskii

private theorem cluster_escaping_at
    (h : ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable)
    (hm : Wins .compact .fin .history X) (hb : CompactBounds X)
    (hn : NowhereLocallyCompactSpace X) :
    ∃ (f : ℕ → X) (p : X), MapClusterPt p atTop f ∧
      ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, f n ∉ K := by
  obtain ⟨p, B, hp, hc⟩ := h
  obtain ⟨U, hu, -⟩ := hp.2 univ isOpen_univ (mem_univ p)
  obtain ⟨B, rfl⟩ := hc.exists_eq_range ⟨U, hu⟩
  have h (n : ℕ) : ¬ WayBelowOpen (B n) univ := by
    intro hw
    obtain ⟨K, hk, hs⟩ := hb _ hw
    obtain ⟨ho, hne⟩ := hp.1 _ (mem_range_self n)
    exact (hne.mono (interior_maximal hs ho)).ne_empty (hn.out _ hk)
  obtain ⟨f, hf, he⟩ := escaping_selection hm (fun n ↦ B n.unpair.1) fun _ ↦ h _
  refine ⟨f, p, mapClusterPt_iff_frequently.mpr ?_, he⟩
  intro U hu
  obtain ⟨V, hv, ho, hpV⟩ := mem_nhds_iff.mp hu
  obtain ⟨_, ⟨j, rfl⟩, hs⟩ := hp.2 _ ho hpV
  refine frequently_atTop.mpr fun n ↦ ⟨Nat.pair j n, Nat.right_le_pair _ _, hv (hs ?_)⟩
  simpa using hf (Nat.pair j n)

/-- A single countable local π-base is enough for the pseudoradial argument. -/
theorem not_nowhere_of_piBase_pseudoradial [RadialMore.Pseudo X]
    (h : ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X := by
  intro hn
  obtain ⟨f, p, hc, he⟩ := cluster_escaping_at h hm (CompactBounds.of_pseudoradial hm hr) hn
  obtain ⟨x, -, φ, hφ, ht⟩ := RadialMore.Pseudo.subsequence_in_open isOpen_univ
    (mem_univ p) hc
  obtain ⟨n, h⟩ := (hφ.tendsto_atTop.eventually (he _ ht.isCompact_insert_range)).exists
  exact h (mem_insert_of_mem _ (mem_range_self n))

open SatE

/-- A single countable local π-base is enough for the compactly coherent argument. -/
theorem not_nowhere_of_piBase_kOne [CompactlyCoherentSpace X]
    (h : ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X := by
  intro hn
  obtain ⟨f, p, hc, he⟩ := cluster_escaping_at h hm (CompactBounds.of_kOne hm hr) hn
  obtain ⟨m, hm⟩ := eventually_atTop.mp (he _ (IsCompact.saturation (isCompact_singleton (x := p))))
  let D := ⋃ i ∈ {i | m ≤ i}, closure ({f i} : Set X)
  have hd : IsClosed D := by
    refine (CompactlyCoherentSpace.isClosed_iff _).mpr fun K hk ↦ ?_
    obtain ⟨b, hb⟩ := eventually_atTop.mp (he _ (IsCompact.saturation hk))
    let T := {i : ℕ | m ≤ i ∧ i < b}
    have hfin : T.Finite := (finite_lt_nat b).subset fun _ h ↦ h.2
    have eq : (Subtype.val : K → X) ⁻¹' D =
        Subtype.val ⁻¹' (⋃ i ∈ T, closure ({f i} : Set X)) := by
      ext x
      constructor
      · intro h
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (show x.val ∈ D from h)
        exact mem_iUnion₂.mpr
          ⟨i, ⟨hi, lt_of_not_ge fun hbi ↦ hb i hbi
            (mem_saturation_iff.mpr ⟨x, x.property, hxi⟩)⟩, hxi⟩
      · intro h
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (show x.val ∈ ⋃ i ∈ T, closure ({f i} : Set X) from h)
        exact mem_iUnion₂.mpr ⟨i, hi.1, hxi⟩
    rw [eq]
    exact (hfin.isClosed_biUnion fun _ _ ↦ isClosed_closure).preimage continuous_subtypeVal
  have hp : p ∉ D := by
    intro h
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp h
    exact hm _ hi (mem_saturation_iff.mpr ⟨_, rfl, hi'⟩)
  obtain ⟨i, hi, h⟩ := ((mapClusterPt_iff_frequently.mp hc _
    (hd.isOpen_compl.mem_nhds hp)).and_eventually (eventually_ge_atTop m)).exists
  exact hi (mem_iUnion₂.mpr ⟨i, h, subset_closure rfl⟩)

variable [CountablePiCharacter X]

/-- A nonempty pseudoradial space with countable π-character and both
k-cover properties has a point with a compact neighbourhood. -/
theorem not_nowhere_of_pseudoradial [RadialMore.Pseudo X] (hne : ¬ IsEmpty X)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_pseudoradial
    ⟨(not_isEmpty_iff.mp hne).some, CountablePiCharacter.out _⟩ hm hr

/-- A nonempty compactly coherent space with countable π-character and both
k-cover properties has a point with a compact neighbourhood. -/
theorem not_nowhere_of_kOne [CompactlyCoherentSpace X] (hne : ¬ IsEmpty X)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_kOne
    ⟨(not_isEmpty_iff.mp hne).some, CountablePiCharacter.out _⟩ hm hr

end TopologyByExample.CoverGames
