/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactGameSelections
public import TopologyByExample.Theorems.GridProperties
public import TopologyByExample.Theorems.MengerCategory
public import TopologyByExample.Theorems.PointGames
import TopologyByExample.Theorems.OrdinalCardinalities
import all TopologyByExample.Theorems.LeafBundle027
import Mathlib.Tactic.TypeStar

/-!
# Finding one point of countable π-character

In a semiregular space of second category, a winning Menger strategy gives
a point with a countable local π-base under either hereditary Lindelöfness
or cardinality ℵ₁. The proof recursively chooses regular open sets, keeping
finite unions from being dense on a fixed open set. We apply this to find
compact neighbourhoods from k-cover games.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample.CoverGames

open Sapirovskii

variable {X : Type*} [TopologicalSpace X]

private theorem choose_open [SemiregularSpace X]
    (hn : ¬ ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable)
    (W : Set X) (hW : IsOpen W) (x : X) (P : Set (Set X)) (hp : P.Countable) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧
      ∀ D ⊆ P, D.Finite → ¬ W ⊆ closure (⋃₀ D) → ¬ W ⊆ closure (⋃₀ insert A D) := by
  let T := {D : Set (Set X) | (D.Finite ∧ D ⊆ P) ∧ ¬ W ⊆ closure (⋃₀ D)}
  let R (D : Set (Set X)) := W ∩ (closure (⋃₀ D))ᶜ
  have ht : T.Countable := (countable_ofPred_finite_subset hp).mono fun _ h ↦ h.1
  have hr (D) : IsOpen (R D) := hW.inter isClosed_closure.isOpen_compl
  have hb : ¬ ∀ U : Set X, IsOpen U → x ∈ U → ∃ V ∈ R '' T, V ⊆ U := by
    intro hall
    refine hn ⟨x, _, ⟨?_, hall⟩, ht.image R⟩
    rintro _ ⟨D, hd, rfl⟩
    obtain ⟨y, hy, hmiss⟩ := not_subset.mp hd.2
    exact ⟨hr D, y, hy, hmiss⟩
  push Not at hb
  obtain ⟨U, hu, hxu, hbad⟩ := hb
  obtain ⟨A, hA, hxA, hau⟩ := SemiregularSpace.isTopologicalBasis.exists_subset_of_mem_open hxu hu
  refine ⟨A, SemiregularSpace.isTopologicalBasis.isOpen hA, hxA, fun D hd hf hmiss hs ↦ ?_⟩
  apply hbad _ (mem_image_of_mem R (show D ∈ T from ⟨⟨hf, hd⟩, hmiss⟩))
  have he : R D ⊆ closure A := by
    rw [sUnion_insert, closure_union] at hs
    exact fun _ h ↦ (hs h.1).resolve_right h.2
  exact (interior_maximal he (hr D)).trans (by
    rw [show interior (closure A) = A from hA]
    exact hau)

private theorem choose_omegaOne [SemiregularSpace X]
    {W : Set X} (ho : IsOpen W) (hw : W.Nonempty)
    (h : ∀ U : Set (Set X), Legal .point U → ∃ D ⊆ U, D.Finite ∧ W ⊆ closure (⋃₀ D))
    (hn : ¬ ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable)
    (mark : OmegaOne → Set (Set X) → X) :
    ∃ A : OmegaOne → Set X, (∀ a, IsOpen (A a)) ∧ (∀ a, mark a (A '' Iio a) ∈ A a) ∧
      ∀ t : Set OmegaOne, ⋃₀ (A '' t) ≠ univ := by
  classical
  choose! f hf hx hstep using fun a P hp ↦ choose_open hn W ho (mark a P) P hp
  let A : OmegaOne → Set X := (wellFounded_lt (α := OmegaOne)).fix
    (fun a rec ↦ f a (range fun b : Iio a ↦ rec b b.property))
  have ha (a : OmegaOne) : A a = f a (A '' Iio a) := by
    have he : A a = f a (range fun b : Iio a ↦ A b) := WellFounded.fix_eq _ _ _
    rw [he, image_eq_range]
  have hcount (a : OmegaOne) : (A '' Iio a).Countable := (OmegaOne.countable_Iio a).image A
  have hopen (a) : IsOpen (A a) := ha a ▸ hf a _ (hcount a)
  have hsmall (s : Finset OmegaOne) : ¬ W ⊆ closure (⋃₀ (A '' (s : Set OmegaOne))) := by
    refine s.induction_on_max (by simpa using hw.ne_empty) ?_
    intro a t ht ih
    have hsub : A '' (t : Set OmegaOne) ⊆ A '' Iio a := image_mono fun _ hi ↦ ht _ hi
    rw [Finset.coe_insert, image_insert_eq, ha a]
    exact hstep a _ (hcount a) _ hsub (t.finite_toSet.image A) ih
  refine ⟨A, hopen, ?_, ?_⟩
  · intro a
    rw [ha a]
    exact hx a _ (hcount a)
  · intro S hall
    have hl : Legal .point (A '' S) := by
      refine ⟨?_, ?_, fun h ↦ (h rfl).elim, ?_⟩
      · obtain ⟨x, -⟩ := hw
        obtain ⟨u, hu, -⟩ := mem_sUnion.mp (show x ∈ ⋃₀ (A '' S) by rw [hall]; trivial)
        exact ⟨u, hu⟩
      · rintro _ ⟨b, -, rfl⟩
        exact hopen _
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (show x ∈ ⋃₀ (A '' S) by rw [hall]; trivial)
      exact ⟨u, hu, singleton_subset_iff.mpr hxu⟩
    obtain ⟨D, hd, hf, hcov⟩ := h _ hl
    obtain ⟨t, -, ht, rfl⟩ := hf.exists_subset_finite_image_eq hd
    exact hsmall ht.toFinset (by simpa using hcov)

/-- In a hereditarily Lindelöf semiregular space, a nonempty open region
on which every open cover has a finite subfamily with dense union suffices
for the existence of a point of countable π-character. -/
theorem exists_localPiBase_of_finite_dense [HereditarilyLindelofSpace X] [SemiregularSpace X]
    {W : Set X} (ho : IsOpen W) (hw : W.Nonempty)
    (h : ∀ U : Set (Set X), Legal .point U → ∃ D ⊆ U, D.Finite ∧ W ⊆ closure (⋃₀ D)) :
    ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable := by
  classical
  have : Nonempty X := hw.to_type
  by_contra hn
  have hmark (P : Set (Set X)) : ∃ x : X, ⋃₀ P ≠ univ → x ∉ ⋃₀ P := by
    by_cases he : ⋃₀ P = univ
    · exact ⟨Classical.arbitrary X, fun h ↦ (h he).elim⟩
    obtain ⟨x, hx⟩ := not_forall.mp (mt eq_univ_of_forall he)
    exact ⟨x, fun _ ↦ hx⟩
  choose m hm using hmark
  obtain ⟨A, hopen, hx, hmiss⟩ := choose_omegaOne ho hw h hn (fun _ ↦ m)
  obtain ⟨s, hs, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ a, A a)).elim_countable_subcover
    A hopen Subset.rfl
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_countable hs
  obtain ⟨a, hba⟩ := exists_gt b
  apply hm _ (hmiss (Iio a))
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov (mem_iUnion.mpr ⟨a, hx a⟩))
  exact mem_sUnion.mpr ⟨A c, mem_image_of_mem _ (show c ∈ Iio a from (hb hc).trans_lt hba), hxc⟩

/-- In a semiregular space of cardinality ℵ₁, a nonempty open region on
which each open cover has a finite subfamily with dense union yields a
point of countable π-character. -/
theorem exists_localPiBase_of_alephOne [SemiregularSpace X]
    (hsize : Cardinal.mk X = Cardinal.aleph 1) {W : Set X} (ho : IsOpen W) (hw : W.Nonempty)
    (h : ∀ U : Set (Set X), Legal .point U → ∃ D ⊆ U, D.Finite ∧ W ⊆ closure (⋃₀ D)) :
    ∃ p : X, ∃ B : Set (Set X), IsLocalPiBase p B ∧ B.Countable := by
  by_contra hn
  obtain ⟨e⟩ : Nonempty (OmegaOne ≃ X) := Cardinal.lift_mk_eq'.mp (by
    rw [OrdinalCardinalities.omegaOne, hsize, Cardinal.lift_aleph, Cardinal.lift_aleph,
      Ordinal.lift_one, Ordinal.lift_one])
  obtain ⟨A, -, hx, hmiss⟩ := choose_omegaOne ho hw h hn (fun a _ ↦ e a)
  apply hmiss univ
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨a, rfl⟩ := e.surjective x
  exact mem_sUnion.mpr ⟨A a, mem_image_of_mem _ (mem_univ a), hx a⟩

variable {X : Type*} [TopologicalSpace X] [SemiregularSpace X]

/-- Hereditary Lindelöfness or cardinality ℵ₁ gives a countable local π-base
somewhere in a nonmeagre semiregular strategically Menger space. -/
theorem exists_localPiBase_of_secondCategory_menger
    (h : ¬ IsMeagre (univ : Set X))
    (hs : HereditarilyLindelofSpace X ∨ Cardinal.mk X = Cardinal.aleph 1)
    (hm : Wins .point .fin .history X) :
    ∃ p : X, ∃ B : Set (Set X), Sapirovskii.IsLocalPiBase p B ∧ B.Countable := by
  obtain ⟨W, ho, hw, hc⟩ := SatE.exists_open_finite_dense_of_secondCategory hm h
  rcases hs with hl | hs
  · exact exists_localPiBase_of_finite_dense ho hw hc
  · exact exists_localPiBase_of_alephOne hs ho hw hc

private theorem piBase_of_secondCategory (h : ¬ IsMeagre (univ : Set X))
    (hs : HereditarilyLindelofSpace X ∨ Cardinal.mk X = Cardinal.aleph 1)
    (hm : Wins .compact .fin .history X) :
    ∃ p : X, ∃ B : Set (Set X), Sapirovskii.IsLocalPiBase p B ∧ B.Countable :=
  exists_localPiBase_of_secondCategory_menger h hs
    (point_of_finite_choices (k := .compact) (fun _ hs ↦ hs) (fun _ ↦ isCompact_singleton)
      (fun _ ↦ le_rfl) hm)

/-- The pseudoradial compact neighbourhood test at cardinality ℵ₁. -/
theorem not_nowhere_of_secondCategory_alephOne_pseudoradial [RadialMore.Pseudo X]
    (h : ¬ IsMeagre (univ : Set X)) (hs : Cardinal.mk X = Cardinal.aleph 1)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_pseudoradial (piBase_of_secondCategory h (.inr hs) hm) hm hr

/-- The compactly coherent compact neighbourhood test at cardinality ℵ₁. -/
theorem not_nowhere_of_secondCategory_alephOne_kOne [CompactlyCoherentSpace X]
    (h : ¬ IsMeagre (univ : Set X)) (hs : Cardinal.mk X = Cardinal.aleph 1)
    (hm : Wins .compact .fin .history X) (hr : Wins .compact .one .sequence X) :
    ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_kOne (piBase_of_secondCategory h (.inr hs) hm) hm hr

variable [HereditarilyLindelofSpace X]

/-- The pseudoradial compact neighbourhood test under hereditary Lindelöfness. -/
theorem not_nowhere_of_secondCategory_pseudoradial [RadialMore.Pseudo X]
    (h : ¬ IsMeagre (univ : Set X)) (hm : Wins .compact .fin .history X)
    (hr : Wins .compact .one .sequence X) : ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_pseudoradial (piBase_of_secondCategory h (.inl ‹_›) hm) hm hr

/-- The compactly coherent compact neighbourhood test under hereditary Lindelöfness. -/
theorem not_nowhere_of_secondCategory_kOne [CompactlyCoherentSpace X]
    (h : ¬ IsMeagre (univ : Set X)) (hm : Wins .compact .fin .history X)
    (hr : Wins .compact .one .sequence X) : ¬ NowhereLocallyCompactSpace X :=
  not_nowhere_of_piBase_kOne (piBase_of_secondCategory h (.inl ‹_›) hm) hm hr

end TopologyByExample.CoverGames
