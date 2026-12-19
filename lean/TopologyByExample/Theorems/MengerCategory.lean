/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.ParacompactStrategy
public import TopologyByExample.Theorems.PolishSpacesProperties
import all TopologyByExample.Theorems.CoverGames
import all TopologyByExample.Theorems.TelgarskyMenger

/-!
# A compact neighbourhood from a Menger strategy

If no open region has a finite dense subfamily from each cover, construct successive
dense open unions of disjoint patches labelled by histories of the game. A point in all
these unions determines a play in which every response misses that point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.SatE

variable {X : Type*} [TopologicalSpace X]

private structure Level (X : Type*) [TopologicalSpace X] where
  patches : Set (Set X)
  op : ∀ V ∈ patches, IsOpen V
  pair : patches.PairwiseDisjoint id
  dense : Dense (⋃₀ patches)
  play : patches → ℕ → Set (Set X)
  legal : ∀ V i, CoverGames.Legal .point (play V i)

private def Follows (F : (ℕ → Set (Set X)) → ℕ → Set (Set X)) (n : ℕ)
    (d : Level X) (V : Set X) (p : ℕ → Set (Set X)) : Prop :=
  Disjoint V (⋃₀ F p n) ∧ ∀ W : d.patches, (V ∩ W.val).Nonempty →
    ∀ i < n, p i = d.play W i

private theorem nextLevel {F : (ℕ → Set (Set X)) → ℕ → Set (Set X)}
    (h : ∀ p n, (∀ i < n, CoverGames.Legal .point (p i)) →
      ¬ (interior (kset F p n)).Nonempty)
    (n : ℕ) (d : Level X) :
    ∃ e : Level X, ∀ V : e.patches, Follows F n d V.val (e.play V) := by
  let G : Set (Set X) := {V | IsOpen V ∧ V.Nonempty ∧
    ∃ p : ℕ → Set (Set X), (∀ i, CoverGames.Legal .point (p i)) ∧ Follows F n d V p}
  obtain ⟨D, hD⟩ := zorn_subset {D : Set (Set X) | D ⊆ G ∧ D.PairwiseDisjoint id}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun _ h ↦ (hc h).1,
      (pairwiseDisjoint_sUnion hchain.directedOn).mpr fun _ h ↦ (hc h).2⟩,
      fun _ h ↦ subset_sUnion_of_mem h⟩
  choose p hp hf using fun V : D ↦ (hD.prop.1 V.property).2.2
  refine ⟨⟨D, fun _ h ↦ (hD.prop.1 h).1, hD.prop.2, ?_, p, hp⟩, hf⟩
  refine dense_iff_inter_open.mpr fun O ho hOn ↦ ?_
  obtain ⟨x, hx, hx'⟩ := d.dense.inter_open_nonempty O ho hOn
  obtain ⟨W, hw', hxw⟩ := mem_sUnion.mp hx'
  let P : d.patches := ⟨W, hw'⟩
  have hl : ∀ i < n, CoverGames.Legal .point (d.play P i) := fun i _ ↦ d.legal P i
  have hopen := ho.inter (d.op W hw')
  have hns : ¬ O ∩ W ⊆ kset F (d.play P) n := by
    intro hs
    exact h _ _ hl ⟨x, interior_maximal hs hopen ⟨hx, hxw⟩⟩
  obtain ⟨y, hy, hmiss⟩ := not_subset.mp hns
  rw [kset, mem_iInter, not_forall] at hmiss
  obtain ⟨U, hu⟩ := hmiss
  let V := (O ∩ W) ∩ (closure (resp F (d.play P) n U.val))ᶜ
  have hv : V ∈ G := by
    refine ⟨hopen.inter isClosed_closure.isOpen_compl, ⟨y, hy, hu⟩, extend (d.play P) n U.val,
      extend_legal hl U.property, disjoint_left.mpr fun _ ha hb ↦ ha.2 (subset_closure hb), ?_⟩
    rintro Q ⟨z, hz, hzq⟩ i hi
    have he : P = Q := Subtype.ext (by
      by_contra hn
      exact disjoint_left.mp (d.pair hw' Q.property hn) hz.1.2 hzq)
    rw [← he, extend_of_lt hi]
  by_contra hn
  have hdis : ∀ T ∈ D, Disjoint V T := fun T hT ↦ disjoint_left.mpr fun t ht htT ↦
    hn ⟨t, ht.1.1, mem_sUnion.mpr ⟨T, hT, htT⟩⟩
  have hi : insert V D ⊆ G ∧ (insert V D).PairwiseDisjoint id :=
    ⟨insert_subset hv hD.prop.1, hD.prop.2.insert fun T h _ ↦ hdis T h⟩
  exact hv.2.1.ne_empty (disjoint_self.mp (hdis V (hD.2 hi (subset_insert _ _) (mem_insert V D))))

private theorem exists_interior_kset
    (hw : CoverGames.Wins .point .fin .history X) (hm : ¬ IsMeagre (univ : Set X)) :
    ∃ F : (ℕ → Set (Set X)) → ℕ → Set (Set X),
      (∀ U : ℕ → Set (Set X), (∀ n, CoverGames.Legal .point (U n)) →
        ∀ n, F U n ⊆ U n ∧ (F U n).Finite) ∧
      ∃ p n, (∀ i < n, CoverGames.Legal .point (p i)) ∧ (interior (kset F p n)).Nonempty := by
  obtain ⟨F, hF, hwin⟩ := hw.out
  refine ⟨F, fun U hl ↦ (hwin U hl).1, ?_⟩
  by_contra hno
  have h (p : ℕ → Set (Set X)) (n : ℕ) (hl : ∀ i < n, CoverGames.Legal .point (p i)) :
      ¬ (interior (kset F p n)).Nonempty := fun hp ↦ hno ⟨p, n, hl, hp⟩
  have hu : CoverGames.Legal .point ({univ} : Set (Set X)) := by
    refine ⟨singleton_nonempty _, ?_, fun h ↦ (h rfl).elim, fun s _ ↦ ⟨univ, rfl, subset_univ s⟩⟩
    rintro _ rfl
    exact isOpen_univ
  let first : Level X := ⟨{univ}, by simp, by simp, by simp, fun _ _ ↦ {univ}, fun _ _ ↦ hu⟩
  choose next hnext using nextLevel h
  let d : ℕ → Level X := Nat.rec first next
  have hs (n : ℕ) (V : (d (n + 1)).patches) :
      Follows F n (d n) V.val ((d (n + 1)).play V) := hnext n (d n) V
  have hr : (⋂ n, ⋃₀ (d n).patches) ∈ residual X :=
    countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (isOpen_sUnion (d n).op) (d n).dense
  have hne : (⋂ n, ⋃₀ (d n).patches).Nonempty := by
    by_contra hn
    exact hm (mem_of_superset hr fun x hx ↦ (hn ⟨x, hx⟩).elim)
  obtain ⟨x, hx⟩ := hne
  choose v hv hxv using fun n ↦ mem_sUnion.mp (mem_iInter.mp hx n)
  let V (n : ℕ) : (d n).patches := ⟨v n, hv n⟩
  let q (n : ℕ) := (d (n + 1)).play (V (n + 1)) n
  have he (i n : ℕ) (hi : i ≤ n) : q i = (d (n + 1)).play (V (n + 1)) i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ m him ih =>
      exact ih.trans ((hs (m + 1) (V (m + 2))).2 (V (m + 1))
        ⟨x, hxv _, hxv _⟩ i (Nat.lt_succ_of_le him)).symm
  obtain ⟨u, hum, hxu⟩ := (hwin q (fun n ↦ (d (n + 1)).legal (V (n + 1)) n)).2 {x} ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hum
  rw [hF q _ n (fun i hi ↦ he i n hi)] at hn
  exact disjoint_left.mp (hs n (V (n + 1))).1 (hxv _) ⟨u, hn, hxu rfl⟩

/-- A nonmeagre space with a winning Menger strategy has a nonempty open region
on which each open cover admits a finite subfamily with dense union. -/
theorem exists_open_finite_dense_of_secondCategory
    (hw : CoverGames.Wins .point .fin .history X) (hm : ¬ IsMeagre (univ : Set X)) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ ∀ U : Set (Set X), CoverGames.Legal .point U →
      ∃ D ⊆ U, D.Finite ∧ W ⊆ closure (⋃₀ D) := by
  obtain ⟨F, hf, p, n, hp, hn⟩ := exists_interior_kset hw hm
  refine ⟨_, isOpen_interior, hn, fun U hu ↦ ?_⟩
  obtain ⟨hsub, hfin⟩ := hf (extend p n U) (extend_legal hp hu) n
  rw [extend_of_le le_rfl] at hsub
  exact ⟨_, hsub, hfin, fun _ hx ↦ mem_iInter.mp (interior_subset hx) ⟨U, hu⟩⟩

/-- A nonmeagre paracompact space with a winning Menger strategy has a compact
neighbourhood of some point. -/
theorem not_nowhereLocallyCompact_of_paracompact_strategicallyMenger [ParacompactSpace X]
    (hw : CoverGames.Wins .point .fin .history X) (hm : ¬ IsMeagre (univ : Set X)) :
    ¬ NowhereLocallyCompactSpace X := by
  intro h
  obtain ⟨F, hf, p, n, hp, hn⟩ := exists_interior_kset hw hm
  exact hn.ne_empty (h.out _ (isCompact_kset_of_paracompact hf hp))

end TopologyByExample.SatE
