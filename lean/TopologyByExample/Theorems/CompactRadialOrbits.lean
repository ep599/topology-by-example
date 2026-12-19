/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CompactHausdorffProperties
public import TopologyByExample.Theorems.CompactTests
public import TopologyByExample.Theorems.DomainTheoryCore
public import TopologyByExample.Theorems.HomeomorphismGroupProperties
public import TopologyByExample.Theorems.RadialMore
import all TopologyByExample.Theorems.FilteredCoincidences
import all TopologyByExample.Theorems.PseudoradialSequences
import TopologyByExample.Spaces.StoneCechNaturals
import TopologyByExample.Theorems.CompactHausdorffClasses
import TopologyByExample.Theorems.DispersionSetWellFiltered
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.TypeStar

/-!
# Finite commuting orbits in pseudoradial spaces

Restrict the common generalisation test to closed sets. For commuting
homeomorphisms the test controls the action on maximal points. Minimising
the number of orbits meeting a locally closed subspace then gives a
finiteness result on compact probes without convergent sequences.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology

namespace TopologyByExample.CompactRadialOrbits

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two points have a common generalisation in the prescribed set. -/
def Contact (W : Set X) (x y : X) : Prop :=
  ∃ z ∈ W, SpecLE x z ∧ SpecLE y z

section Contact

variable [WellFilteredSpace X] [CoherentSpace X]

/-- Common generalisations can be required to belong to any fixed closed set. -/
theorem closed_contact [CompactSpace Y] [RegularSpace Y] {W : Set X} (hw : IsClosed W)
    {f g : Y → X} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {t | Contact W (f t) (g t)} := by
  refine isClosed_of_closure_subset fun t ht ↦ ?_
  let B (N : Set Y) := saturation (f '' N) ∩ saturation (g '' N)
  let S := {b | ∃ N ∈ 𝓝 t, IsClosed N ∧ B N = b}
  have hm (f : Y → X) : Monotone fun N ↦ saturation (f '' N) :=
    fun _ _ h _ ha U hu ↦ ha U ⟨hu.1, (image_mono h).trans hu.2⟩
  have hb : Monotone B := fun _ _ h ↦ inter_subset_inter (hm f h) (hm g h)
  have hne : S.Nonempty := ⟨B univ, univ, univ_mem, isClosed_univ, rfl⟩
  have hd : DirectedOn (· ⊇ ·) S := by
    rintro _ ⟨M, hm, hc, rfl⟩ _ ⟨N, hn, hd, rfl⟩
    exact ⟨_, ⟨M ∩ N, inter_mem hm hn, hc.inter hd, rfl⟩, hb inter_subset_left,
      hb inter_subset_right⟩
  have hcs : ∀ b ∈ S, IsCompact b ∧ IsSaturated b := by
    rintro _ ⟨N, -, hc, rfl⟩
    have hF := isSaturated_saturation (f '' N)
    have hG := isSaturated_saturation (g '' N)
    exact ⟨CoherentSpace.isCompact_inter _ _ (IsCompact.saturation (hc.isCompact.image hf)) hF
      (IsCompact.saturation (hc.isCompact.image hg)) hG, hF.inter hG⟩
  have hmeet : ¬ ⋂₀ S ⊆ Wᶜ := by
    intro h
    obtain ⟨_, ⟨N, hn, _, rfl⟩, hs⟩ :=
      WellFilteredSpace.exists_subset_of_sInter_subset S hne hd hcs Wᶜ hw.isOpen_compl h
    obtain ⟨s, hsn, z, hzw, hzf, hzg⟩ := mem_closure_iff_nhds.mp ht N hn
    exact hs ⟨mem_saturation_iff.mpr ⟨_, mem_image_of_mem f hsn, hzf⟩,
      mem_saturation_iff.mpr ⟨_, mem_image_of_mem g hsn, hzg⟩⟩ hzw
  obtain ⟨z, hz, hwz⟩ := not_subset.mp hmeet
  exact ⟨z, not_not.mp hwz, specLE_iff_specializes.mpr
    (specializes_of_mem_saturated_images hf fun N hn hc ↦ (hz _ ⟨N, hn, hc, rfl⟩).1),
    specLE_iff_specializes.mpr
    (specializes_of_mem_saturated_images hg fun N hn hc ↦ (hz _ ⟨N, hn, hc, rfl⟩).2)⟩

private theorem closed_graph [CompactlyGeneratedSpace X] {W : Set X} (hw : IsClosed W)
    {f : X → X} (hf : Continuous f) : IsClosed {x | Contact W x (f x)} :=
  CompactlyGeneratedSpace.isClosed' fun _ _ _ _ _ hg ↦ closed_contact hw hg (hf.comp hg)

end Contact

private theorem closed_boundary {A : Set X} (ha : IsLocallyClosed A) :
    IsClosed (closure A \ A) := by
  obtain ⟨U, F, hu, hf, rfl⟩ := ha
  have he : closure (U ∩ F) \ (U ∩ F) = closure (U ∩ F) ∩ Uᶜ := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, fun hx ↦ h.2 ⟨hx, closure_minimal inter_subset_right hf h.1⟩⟩,
      fun h ↦ ⟨h.1, fun hx ↦ h.2 hx.1⟩⟩
  rw [he]
  exact isClosed_closure.inter hu.isClosed_compl

private def Peak (W : Set X) (b : X) : Prop :=
  b ∈ W ∧ ∀ z ∈ W, SpecLE b z → z = b

private theorem above [WellFilteredSpace X] [T0Space X] {W : Set X}
    (hw : IsClosed W) {x : X} (hx : x ∈ W) : ∃ b, Peak W b ∧ SpecLE x b := by
  let : Preorder X := specializationPreorder X
  have he (a b : X) : a ≤ b ↔ SpecLE a b := specializes_iff_mem_closure
  have : DSpace X := dSpace_of_wellFilteredSpace
  have hub : ∀ D ⊆ W, IsChain (· ≤ ·) D → ∀ y ∈ D, ∃ s ∈ W, ∀ z ∈ D, z ≤ s := by
    intro D hD hch y hy
    have hd : DirectedOn SpecLE D := by
      simpa only [← funext fun a ↦ funext fun b ↦ propext (he a b)] using hch.directedOn
    obtain ⟨s, hs, hsc⟩ := DSpace.exists_lub_and_mem_closure D ⟨y, hy⟩ hd
    exact ⟨s, closure_minimal hD hw hsc, fun z hz ↦ (he _ _).mpr (hs.1 z hz)⟩
  obtain ⟨b, hxb, hb⟩ := zorn_le_nonempty₀ W hub x hx
  exact ⟨b, ⟨hb.1, fun z hz h ↦ ((he _ _).mp (hb.2 hz ((he _ _).mpr h))).antisymm h⟩,
    (he _ _).mp hxb⟩

section Probes


private theorem finite_of_compact_countable (hy : ¬ HasNontrivialConvergentSequence Y)
    {P : Set Y} (hp : IsCompact P) (hc : P.Countable) : P.Finite := by
  by_contra hi
  have hi : P.Infinite := hi
  let v := Set.Infinite.natEmbedding _ hi
  let f : ℕ → Y := Subtype.val ∘ v
  have hf : Function.Injective f := Subtype.val_injective.comp v.injective
  have hs (n : ℕ) : f n ∈ P := (v n).property
  obtain ⟨z, -, φ, hm, ht⟩ :=
    DispersionSetWellFiltered.exists_tendsto_subseq hp hc hs
  exact hy ⟨_, z, hf.comp hm.injective, ht⟩

private theorem avoid_point (hy : ¬ HasNontrivialConvergentSequence Y)
    {P : Set Y} (hp : IsCompact P) (hi : P.Infinite) (z : Y) :
    ∃ Q ⊆ P, IsCompact Q ∧ Q.Infinite ∧ z ∉ Q := by
  by_contra! hn
  let v := Set.Infinite.natEmbedding _ hi
  let f : ℕ → Y := Subtype.val ∘ v
  have hf : Function.Injective f := Subtype.val_injective.comp v.injective
  have hs (n : ℕ) : f n ∈ P := (v n).property
  refine hy ⟨f, z, hf, tendsto_nhds.mpr fun U hu hz ↦ ?_⟩
  have ht : (P ∩ Uᶜ).Finite := by
    by_contra hk
    exact (hn _ inter_subset_left (hp.inter_right hu.isClosed_compl) hk).2 hz
  have he := (ht.preimage hf.injOn).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at he
  exact he.mono fun n h ↦ by_contra fun h' ↦ h ⟨hs n, h'⟩

private theorem avoid_finite (hy : ¬ HasNontrivialConvergentSequence Y)
    {S : Set Y} (hs : S.Finite) {P : Set Y} (hp : IsCompact P) (hi : P.Infinite) :
    ∃ Q ⊆ P, IsCompact Q ∧ Q.Infinite ∧ ∀ q ∈ Q, q ∉ S := by
  induction S, hs using Finite.induction_on with
  | empty => exact ⟨_, Subset.rfl, hp, hi, fun _ _ ↦ id⟩
  | @insert z S _ _ ih =>
    obtain ⟨D, hd, hc, hf, hn⟩ := ih
    obtain ⟨Q, hq, hk, hi', ho⟩ := avoid_point hy hc hf z
    exact ⟨Q, hq.trans hd, hk, hi', fun q h h' ↦ h'.elim
      (fun he ↦ ho (he ▸ h)) (hn q (hq h))⟩

end Probes

section Regions

variable {Q : Type*} {q : X → Q} {e : Y → X} {A : Set X}

private def Preserves (A : Set X) (h : X ≃ₜ X) : Prop :=
  ∀ x, h x ∈ A ↔ x ∈ A

private theorem Preserves.closure_eq {h : X ≃ₜ X} (hp : Preserves A h) :
    Preserves (closure A) h := by
  have he : h ⁻¹' A = A := Set.ext hp
  exact fun x ↦ Set.ext_iff.mp ((h.preimage_closure A).trans (congrArg closure he)) x

private structure Region (q : X → Q) (e : Y → X) (A : Set X) : Prop where
  localClosed : IsLocallyClosed A
  move : ∀ x ∈ A, ∀ y ∈ A, q x = q y → ∃ h : X ≃ₜ X, h x = y ∧ Preserves A h
  probe : ∃ P : Set Y, IsCompact P ∧ P.Infinite ∧ ∀ y ∈ P, e y ∈ A

private def Least (q : X → Q) (e : Y → X) (A : Set X) : Prop :=
  ∀ ⦃B : Set X⦄, Region q e B → q '' B ⊆ q '' A → q '' A ⊆ q '' B


private theorem dense_label (hq : ∀ (h : X ≃ₜ X) x, q (h x) = q x)
    (he : Continuous e) (hy : ¬ HasNontrivialConvergentSequence Y)
    (ha : Region q e A) (hl : Least q e A) {x : X} (hx : x ∈ A) :
    closure (A ∩ {y | q y = q x}) = closure A := by
  let F := closure (A ∩ {y | q y = q x})
  have hf : IsClosed F := isClosed_closure
  have hp (h : X ≃ₜ X) (hh : Preserves A h) : Preserves F h :=
    Preserves.closure_eq (A := A ∩ {y | q y = q x}) fun y ↦
      and_congr (hh y) (show q (h y) = q x ↔ q y = q x by rw [hq])
  obtain ⟨P, hc, hi, hs⟩ := ha.probe
  by_cases hfin : (P ∩ e ⁻¹' F).Finite
  · obtain ⟨D, hd, hk, hd', hn⟩ := avoid_finite hy hfin hc hi
    have hr : Region q e (A ∩ Fᶜ) := by
      refine ⟨ha.localClosed.inter hf.isOpen_compl.isLocallyClosed, ?_,
        D, hk, hd', fun y h ↦ ⟨hs _ (hd h), fun hh ↦ hn y h ⟨hd h, hh⟩⟩⟩
      intro a ha' b hb hab
      obtain ⟨h, heq, hh⟩ := ha.move a ha'.1 b hb.1 hab
      exact ⟨h, heq, fun y ↦ and_congr (hh y) (not_congr (hp h hh y))⟩
    obtain ⟨a, ⟨h, hn⟩, heq⟩ := hl hr (image_mono inter_subset_left) (mem_image_of_mem q hx)
    exact (hn (subset_closure (show a ∈ A ∩ {y | q y = q x} from ⟨h, heq⟩))).elim
  have hr : Region q e (A ∩ F) := by
    refine ⟨ha.localClosed.inter hf.isLocallyClosed, ?_,
      _, hc.inter_right (hf.preimage he), hfin, fun y h ↦ ⟨hs _ h.1, h.2⟩⟩
    intro a ha' b hb hab
    obtain ⟨h, heq, hh⟩ := ha.move a ha'.1 b hb.1 hab
    exact ⟨h, heq, fun y ↦ and_congr (hh y) (hp h hh y)⟩
  refine Subset.antisymm (closure_mono inter_subset_left) (closure_minimal ?_ hf)
  intro a ha'
  obtain ⟨b, ⟨hb, hb'⟩, heq⟩ := hl hr (image_mono inter_subset_left) (mem_image_of_mem q ha')
  obtain ⟨h, rfl, hh⟩ := ha.move b hb a ha' heq
  exact (hp h hh b).mpr hb'

variable [WellFilteredSpace X] [CoherentSpace X] [CompactlyGeneratedSpace X]
  [AbelianHomeomorphismGroup X]

private theorem fixes_peaks (hq : ∀ (h : X ≃ₜ X) x, q (h x) = q x)
    (he : Continuous e) (hy : ¬ HasNontrivialConvergentSequence Y)
    (ha : Region q e A) (hl : Least q e A) {x : X} (hx : x ∈ A)
    {h : X ≃ₜ X} (hh : Preserves A h)
    (hr : Contact (closure A) x (h x)) {b : X} (hb : Peak (closure A) b) : h b = b := by
  have hs : A ∩ {y | q y = q x} ⊆ {y | Contact (closure A) y (h y)} := by
    rintro y ⟨hy', hqy⟩
    obtain ⟨g, rfl, hg⟩ := ha.move x hx y hy' (Eq.symm hqy)
    obtain ⟨z, hz, hzx, hzy⟩ := hr
    have hcomm : h (g x) = g (h x) :=
      congrArg (fun e : X ≃ₜ X ↦ e x) (AbelianHomeomorphismGroup.out g h)
    exact ⟨g z, (hg.closure_eq _).mpr hz, hzx.map g.continuous,
      hcomm.symm ▸ hzy.map g.continuous⟩
  have hs' := closure_minimal hs (closed_graph isClosed_closure h.continuous)
  rw [dense_label hq he hy ha hl hx] at hs'
  obtain ⟨z, hz, hzb, hzh⟩ := hs' hb.1
  have hback : h.symm z ∈ closure A :=
    (hh.closure_eq _).mp (by simpa using hz)
  have heq : h.symm z = b := hb.2 _ hback (by simpa using hzh.map h.symm.continuous)
  exact (h.symm_apply_eq.mp heq).symm.trans (hb.2 _ hz hzb)

private theorem finite_below [TDSpace X] (hq : ∀ (h : X ≃ₜ X) x, q (h x) = q x)
    (he : Continuous e) (hy : ¬ HasNontrivialConvergentSequence Y)
    (ha : Region q e A) (hl : Least q e A) (hinj : Function.Injective e)
    {b : X} (hb : Peak (closure A) b)
    {P : Set Y} (hk : IsCompact P) (hs : ∀ y ∈ P, e y ∈ A) :
    (P ∩ e ⁻¹' closure {b}).Finite := by
  by_contra hi
  let F := closure ({b} : Set X) \ {b}
  have hf : IsClosed F := closed_boundary (TDSpace.isLocallyClosed_singleton b)
  obtain ⟨t, ht, htb⟩ := (show (P ∩ e ⁻¹' closure {b}).Infinite from hi).nonempty
  have hba : b ∈ A := by
    by_contra hn
    exact (closure_minimal (singleton_subset_iff.mpr
      (show b ∈ closure A \ A from ⟨hb.1, hn⟩)) (closed_boundary ha.localClosed) htb).2 (hs t ht)
  have hr : Region q e (A ∩ F) := by
    refine ⟨ha.localClosed.inter hf.isLocallyClosed, ?_, ?_⟩
    · intro a ha' c hc hac
      obtain ⟨h, rfl, hh⟩ := ha.move a ha'.1 c hc.1 hac
      have hfix := fixes_peaks hq he hy ha hl ha'.1 hh ⟨b, hb.1, ha'.2.1, hc.2.1⟩ hb
      refine ⟨h, rfl, fun y ↦ and_congr (hh y) ?_⟩
      change (SpecLE (h y) b ∧ h y ≠ b) ↔ SpecLE y b ∧ y ≠ b
      conv_lhs => rw [← hfix]
      exact and_congr (Homeomorph.specLE_iff h) (not_congr h.injective.eq_iff)
    · have hin : (P ∩ e ⁻¹' closure {b}).Infinite := hi
      have hcomp := hk.inter_right ((isClosed_closure (s := {b})).preimage he)
      have hfib : (P ∩ e ⁻¹' {b}).Finite := by
        exact Set.Subsingleton.finite (fun y hy' z hz ↦
          hinj ((show e y = b from hy'.2).trans
            (show e z = b from hz.2).symm))
      obtain ⟨D, hd, hd', hi', hn⟩ := avoid_finite hy hfib hcomp hin
      exact ⟨D, hd', hi', fun z hz ↦ ⟨hs _ (hd hz).1, (hd hz).2,
        fun heq ↦ hn z hz ⟨(hd hz).1, heq⟩⟩⟩
  obtain ⟨a, ⟨haa, hab⟩, heq⟩ := hl hr (image_mono inter_subset_left) (mem_image_of_mem q hba)
  obtain ⟨h, hhb, hh⟩ := ha.move a haa b hba heq
  have hfix := fixes_peaks hq he hy ha hl haa hh ⟨b, hb.1, hab.1, hhb.symm ▸ specLE_refl b⟩ hb
  exact hab.2 (h.injective (hhb.trans hfix.symm))


private theorem finite_contacts [TDSpace X] [Finite Q]
    (hq : ∀ (h : X ≃ₜ X) x, q (h x) = q x)
    (he : Continuous e) (hy : ¬ HasNontrivialConvergentSequence Y)
    (ha : Region q e A) (hl : Least q e A) (hinj : Function.Injective e)
    {P : Set Y} (hk : IsCompact P) (hs : ∀ y ∈ P, e y ∈ A)
    {x : X} (hx : x ∈ A) : {y ∈ P | Contact (closure A) x (e y)}.Finite := by
  have : T0Space X := t0Space_of_tdSpace
  let B := {b | Peak (closure A) b ∧ SpecLE x b}
  have hba {b : X} (hb : b ∈ B) : b ∈ A := by
    by_contra hn
    exact (closure_minimal (singleton_subset_iff.mpr
      (show b ∈ closure A \ A from ⟨hb.1.1, hn⟩)) (closed_boundary ha.localClosed) hb.2).2 hx
  have hf : B.Finite := by
    refine Set.Finite.of_finite_image (f := q) (Set.toFinite _) ?_
    intro b hb c hc heq
    obtain ⟨h, hbc, hh⟩ := ha.move b (hba hb) c (hba hc) heq
    have hxc : SpecLE (h x) c := hbc ▸ hb.2.map h.continuous
    have hfix := fixes_peaks hq he hy ha hl hx hh ⟨c, hc.1.1, hc.2, hxc⟩ hb.1
    exact hfix.symm.trans hbc
  refine (hf.biUnion (fun b hb ↦ finite_below hq he hy ha hl hinj hb.1 hk hs)).subset ?_
  rintro y ⟨hp, z, hz, hzx, hzy⟩
  obtain ⟨b, hb, hzb⟩ := above isClosed_closure hz
  exact mem_iUnion₂.mpr ⟨b, ⟨hb, hzx.trans hzb⟩, hp, hzy.trans hzb⟩

end Regions

private theorem closed_of_countable_union [RadialMore.Pseudo X]
    (U : ℕ → Set X) (hc : ∀ n, IsClosed (U n)) (hseq : IsSeqClosed (⋃ n, U n)) :
    IsClosed (⋃ n, U n) := by
  apply RadialMore.Pseudo.out
  intro S hne ord hw hs x ht
  by_contra hx
  choose b hb using fun n ↦ eventually_atTop.mp
    (ht ((hc n).isOpen_compl.mem_nhds (show x ∈ (U n)ᶜ from
      fun h ↦ hx (mem_iUnion.mpr ⟨n, h⟩))))
  have hcof (i : S) : ∃ n, i < b n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hs i.property)
    exact ⟨n, lt_of_not_ge fun h ↦ hb n i h hn⟩
  obtain ⟨s, -, htop⟩ := SequenceLimits.strictCofinal hcof
  exact hx (hseq (fun n ↦ hs (s n).property) (ht.comp htop))

section Countable

variable [CompactSpace Y] [T2Space Y] [WellFilteredSpace X] [CoherentSpace X]
    {e : Y → X} {A : Set X} {P : Set Y}

private theorem finite_for_sequence (he : Continuous e) (hk : IsCompact P)
    (hy : ¬ HasNontrivialConvergentSequence Y)
    (hf : ∀ x ∈ A, {y ∈ P | Contact (closure A) x (e y)}.Finite)
    {f : ℕ → X} {x : X} (hmem : ∀ n, f n ∈ A) (hx : x ∈ A) (ht : Tendsto f atTop (𝓝 x)) :
    ∃ B : Set Y, B.Finite ∧
      ∀ n, ∀ y ∈ P, Contact (closure A) (f n) (e y) → y ∈ B := by
  let g : OnePoint ℕ → X := fun u ↦ u.elim x f
  have hg : Continuous g := (OnePoint.continuous_iff_from_nat g).mpr ht
  let D := {t : OnePoint ℕ × Y | Contact (closure A) (g t.1) (e t.2)}
  have hd : IsClosed D := closed_contact isClosed_closure (hg.comp continuous_fst)
    (he.comp continuous_snd)
  let B := P ∩ Prod.snd '' D
  have hc : IsCompact B := hk.inter_right (hd.isCompact.image continuous_snd).isClosed
  have hb : B.Countable := by
    have hsub : B ⊆ {y ∈ P | Contact (closure A) x (e y)} ∪
        ⋃ n, {y ∈ P | Contact (closure A) (f n) (e y)} := by
      rintro _ ⟨hp, ⟨u, y⟩, h, rfl⟩
      cases u with
      | infty => exact Or.inl ⟨hp, h⟩
      | coe n => exact Or.inr (mem_iUnion.mpr ⟨n, hp, h⟩)
    exact ((hf x hx).countable.union
      (countable_iUnion fun n ↦ (hf _ (hmem n)).countable)).mono hsub
  exact ⟨B, finite_of_compact_countable hy hc hb, fun n y hp h ↦
    ⟨hp, (↑n, y), h, rfl⟩⟩

variable [CompactlyGeneratedSpace X] [RadialMore.Pseudo X]

private theorem impossible (he : Continuous e) (hk : IsCompact P) (hi : P.Infinite)
    (hs : ∀ y ∈ P, e y ∈ A) (ha : IsLocallyClosed A)
    (hy : ¬ HasNontrivialConvergentSequence Y)
    (hf : ∀ x ∈ A, {y ∈ P | Contact (closure A) x (e y)}.Finite) : False := by
  let v := Set.Infinite.natEmbedding _ hi
  let p : ℕ → Y := Subtype.val ∘ v
  have hinj : Function.Injective p := Subtype.val_injective.comp v.injective
  have hp (n : ℕ) : p n ∈ P := (v n).property
  let E := closure A \ A
  have hec : IsClosed E := closed_boundary ha
  let F (y : Y) := {z | Contact (closure A) z (e y)}
  have hfc (y : Y) : IsClosed (F y) := closed_graph isClosed_closure continuous_const
  let U (n : ℕ) := E ∪ F (p n)
  have hu (n : ℕ) : U n ⊆ closure A := by
    rintro z (h | ⟨b, hb, hzb, -⟩)
    · exact h.1
    exact closure_minimal (singleton_subset_iff.mpr hb) isClosed_closure hzb
  have hc : IsClosed (⋃ n, U n) := by
    apply closed_of_countable_union U (fun n ↦ hec.union (hfc _))
    intro f x hmem ht
    by_contra hx
    have hxcl := isClosed_closure.mem_of_tendsto ht
      (Eventually.of_forall fun i ↦ iUnion_subset hu (hmem i))
    have hxE : x ∉ E := fun h ↦ hx (mem_iUnion.mpr ⟨0, Or.inl h⟩)
    have hxa : x ∈ A := by_contra fun h ↦ hxE ⟨hxcl, h⟩
    obtain ⟨m, hm⟩ := eventually_atTop.mp (ht (hec.isOpen_compl.mem_nhds hxE))
    have hhit (i : ℕ) : ∃ n, f (i + m) ∈ F (p n) := by
      obtain ⟨n, h⟩ := mem_iUnion.mp (hmem (i + m))
      exact ⟨n, h.resolve_left (hm _ (Nat.le_add_left _ _))⟩
    have hall (i : ℕ) : f (i + m) ∈ A := by
      by_contra hn
      exact hm _ (Nat.le_add_left _ _) ⟨iUnion_subset hu (hmem _), hn⟩
    have ht' := ht.comp (tendsto_add_atTop_nat m)
    obtain ⟨B, hb, hB⟩ := finite_for_sequence he hk hy hf hall hxa ht'
    have hfin := hb.preimage hinj.injOn
    have hclosed := hfin.isClosed_biUnion fun n _ ↦ hfc (p n)
    apply hx
    refine (iUnion₂_subset fun n _ ↦ subset_union_right.trans (subset_iUnion U n))
      (hclosed.mem_of_tendsto ht' (Eventually.of_forall ?_))
    intro i
    obtain ⟨n, hn⟩ := hhit i
    exact mem_iUnion₂.mpr ⟨n, hB i _ (hp _) hn, hn⟩
  let C := P ∩ e ⁻¹' (⋃ n, U n)
  have hcount : C.Countable := by
    refine (countable_iUnion fun n ↦ (hf _ (hs _ (hp n))).countable).mono ?_
    rintro y ⟨hpy, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨b, hb, hzy, hzp⟩ := hn.resolve_left fun h ↦ h.2 (hs _ hpy)
    exact mem_iUnion.mpr ⟨n, hpy, b, hb, hzp, hzy⟩
  have hfin := finite_of_compact_countable hy (hk.inter_right (hc.preimage he)) hcount
  apply (infinite_range_of_injective hinj).not_finite
  refine hfin.subset (range_subset_iff.mpr fun n ↦ ⟨hp n, ?_⟩)
  exact mem_iUnion.mpr ⟨n, Or.inr ⟨e (p n), subset_closure (hs _ (hp n)),
    specLE_refl _, specLE_refl _⟩⟩

end Countable

variable [TDSpace X] [WellFilteredSpace X] [CoherentSpace X] [CompactlyGeneratedSpace X]
    [RadialMore.Pseudo X] [AbelianHomeomorphismGroup X] [FinitelyManyOrbitsSpace X]

/-- Every infinite compact Hausdorff space admitting a continuous injection into
the space contains a nontrivial convergent sequence. -/
theorem sequence [CompactSpace Y] [T2Space Y] [Infinite Y]
    {e : Y → X} (he : Continuous e) (hinj : Function.Injective e) :
    HasNontrivialConvergentSequence Y := by
  by_contra hy
  have := FinitelyManyOrbitsSpace.out (X := X)
  let q := Quotient.mk (homeoOrbitSetoid X)
  have hq (h : X ≃ₜ X) (x : X) : q (h x) = q x :=
    Eq.symm (Quotient.sound (show ∃ g : X ≃ₜ X, g x = h x from ⟨h, rfl⟩))
  have hall : Region q e univ := by
    refine ⟨isClosed_univ.isLocallyClosed, ?_,
      univ, isCompact_univ, infinite_univ, fun _ _ ↦ mem_univ _⟩
    intro x _ y _ hxy
    obtain ⟨h, hxy⟩ := Quotient.exact hxy
    exact ⟨h, hxy, fun _ ↦ Iff.rfl⟩
  obtain ⟨A, ha, hl⟩ := Set.Finite.exists_minimalFor' (fun A ↦ q '' A)
    {A | Region q e A} (Set.toFinite _) ⟨_, hall⟩
  have ha' : Region q e A := ha
  obtain ⟨P, hk, hi, hs⟩ := ha'.probe
  exact impossible he hk hi hs ha'.localClosed hy
    (fun _ hx ↦ finite_contacts hq he hy ha' hl hinj hk hs hx)

/-- A pseudoradial compactly generated coherent well-filtered T_D space with
finitely many orbits and commuting homeomorphisms cannot contain βℕ. -/
theorem not_containsBetaNat : ¬ ContainsBetaNat X := by
  intro h
  obtain ⟨e, he⟩ := h.out
  have : Infinite (Ultrafilter ℕ) := Infinite.of_injective _ Ultrafilter.pure_injective
  have : ExtremallyDisconnected (Ultrafilter ℕ) := StoneCechNaturals.extremallyDisconnected
  have : FSpace (Ultrafilter ℕ) := CompactHausdorff.extremallyDisconnected_fSpace
  exact CompactHausdorff.fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence
    (sequence he.continuous he.injective)

end TopologyByExample.CompactRadialOrbits
