/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.FiberBounds
public import TopologyByExample.Theorems.GridProperties
public import TopologyByExample.Theorems.PiBases
public import TopologyByExample.Cardinals.Inequalities
import all TopologyByExample.Theorems.FiberBounds
import Mathlib.Tactic.TypeStar

/-!
# Recovering the regular open action from intersections with rectangles

A continuous open map between spaces with π-bases defines a relation on
the two index sets. Record the basic rectangles meeting its graph.
The relation recovers inverse images of regular open sets.

For comparison, David R. MacIver's OrbitRestrictions.lean treats abelian
actions using local π-bases at orbit representatives. The argument here
uses the graph relation for a global π-base and allows nonabelian actions.

Written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov (@ep599).
-/

public section

open Set Topology TopologicalSpace
open Cardinal hiding univ

namespace TopologyByExample.OrbitRestrictions

variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Record which rectangles meet the graph of a map. -/
def rectangles (A : I → Set X) (B : J → Set Y) (f : X → Y) : Set (I × J) :=
  {ij | (A ij.1 ∩ f ⁻¹' B ij.2).Nonempty}

variable {A : I → Set X} {B : J → Set Y}
  (ha : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i, IsOpen (A i) ∧ (A i).Nonempty ∧ A i ⊆ U)
  (hb : ∀ V : Set Y, IsOpen V → V.Nonempty → ∃ j, (B j).Nonempty ∧ B j ⊆ V)

include ha hb in
/-- Every open rectangle meeting the graph contains a basic rectangle meeting it. -/
theorem meets_graph_iff {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f)
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V) :
    (U ∩ f ⁻¹' V).Nonempty ↔
      ∃ i j, A i ⊆ U ∧ B j ⊆ V ∧ (i, j) ∈ rectangles A B f := by
  constructor
  · intro h
    obtain ⟨i, hi, hn, hs⟩ := ha _ (hU.inter (hV.preimage hf)) h
    obtain ⟨j, ⟨y, hy⟩, ht⟩ := hb _ (ho _ hi) (hn.image f)
    obtain ⟨x, hx, rfl⟩ := ht hy
    exact ⟨i, j, hs.trans inter_subset_left, ht.trans
      (image_subset_iff.mpr (hs.trans inter_subset_right)), x, hx, hy⟩
  · rintro ⟨i, j, hi, hj, x, hx, hy⟩
    exact ⟨x, hi hx, hj hy⟩

include ha hb in
/-- Two continuous open maps with the same rectangle incidences agree on
inverse images in the Boolean algebra of regular opens. -/
theorem regularOpen_preimage_eq {f g : X → Y} (hf : Continuous f) (of' : IsOpenMap f)
    (hg : Continuous g) (og : IsOpenMap g) (he : rectangles A B f = rectangles A B g)
    {V : Set Y} (hv : IsRegularOpen V) : f ⁻¹' V = g ⁻¹' V := by
  have hc : closure (f ⁻¹' V) = closure (g ⁻¹' V) := by
    ext x
    rw [mem_closure_iff, mem_closure_iff]
    exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
      rw [meets_graph_iff ha hb hf of' hU hv.isOpen, meets_graph_iff ha hb hg og hU hv.isOpen, he]
  exact (isRegularOpen_iff.mp (hv.preimage hf of')).symm.trans
    ((congrArg interior hc).trans (isRegularOpen_iff.mp (hv.preimage hg og)))

/-- A dense set of size at most the continuum supplies a π-base with at most
that many members if there is countable π-character at each of its points. -/
private theorem small_pi [CountablePiCharacter X] (hd : Cardinals.density X ≤ 𝔠) :
    ∃ T : Set (Set X), #T ≤ 𝔠 ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i : T, IsOpen i.val ∧ i.val.Nonempty ∧ i.val ⊆ U := by
  obtain ⟨D, hD, hsize⟩ := Cardinals.exists_dense_mk_le_density X
  choose L hl hc using fun d : D ↦ CountablePiCharacter.out d.val
  refine ⟨⋃ d, L d, (mk_iUnion_le L).trans (mul_le_of_le aleph0_le_continuum
    (hsize.trans hd) (ciSup_le' fun d ↦ (le_aleph0_iff_set_countable.mpr (hc d)).trans
      aleph0_le_continuum)), ?_⟩
  intro U hu hn
  obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty U hu hn
  obtain ⟨W, hw, hs⟩ := (hl ⟨x, hxD⟩).2 U hu hx
  obtain ⟨ho, hne⟩ := (hl ⟨x, hxD⟩).1 W hw
  exact ⟨⟨W, mem_iUnion.mpr ⟨⟨x, hxD⟩, hw⟩⟩, ho, hne, hs⟩

/-- The orbit, a graph relation and a label in a finite fiber determine a point. -/
theorem torsion_pi [SemiregularSpace X] [CountablePiCharacter X]
    [TorsionHomeomorphismGroup X] [FinitelyManyOrbitsSpace X]
    (hd : Cardinals.density X ≤ 𝔠) : #X ≤ 2 ^ 𝔠 := by
  obtain ⟨T, hsize, hbase⟩ := small_pi hd
  let A : T → Set X := Subtype.val
  have hb (V : Set X) (hv : IsOpen V) (hn : V.Nonempty) :
      ∃ j, (A j).Nonempty ∧ A j ⊆ V := by
    obtain ⟨j, _, hj⟩ := hbase V hv hn
    exact ⟨j, hj⟩
  let q := Quotient.mk (homeoOrbitSetoid X)
  have hmove (x : X) : ∃ f : X ≃ₜ X, f (q x).out = x := Quotient.exact (Quotient.out_eq (q x))
  choose move hm using hmove
  let R := fun x ↦ rectangles A A (move x)
  have hclass {x y : X} (he : q x = q y) (hr : R x = R y) : 𝓝 x = 𝓝 y := by
    have hmem (V : Set X) (hv : IsRegularOpen V) : x ∈ V ↔ y ∈ V := by
      have eq := regularOpen_preimage_eq hbase hb (move x).continuous (move x).isOpenMap
        (move y).continuous (move y).isOpenMap hr hv
      have h := Set.ext_iff.mp eq (q x).out
      simp only [mem_preimage, hm] at h
      rwa [he, hm] at h
    apply inseparable_iff_forall_isOpen.mpr
    intro U hu
    have htest (z : X) : z ∈ U ↔ ∃ V, IsRegularOpen V ∧ z ∈ V ∧ V ⊆ U := by
      refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, hs⟩ ↦ hs hz⟩
      exact SemiregularSpace.isTopologicalBasis.exists_subset_of_mem_open hz hu
    rw [htest, htest]
    constructor
    · rintro ⟨V, hv, hx, hs⟩
      exact ⟨V, hv, (hmem V hv).mp hx, hs⟩
    · rintro ⟨V, hv, hy, hs⟩
      exact ⟨V, hv, (hmem V hv).mpr hy, hs⟩
  have hnum (F : Filter X) : ∃ f : {x : X | 𝓝 x = F} → ℕ, Function.Injective f := by
    have : Finite {x : X | 𝓝 x = F} := HomeoGroups.finite_fiber_torsion F
    exact Countable.exists_injective_nat _
  choose label hinj using hnum
  let num := fun x : X ↦ label (𝓝 x) ⟨x, rfl⟩
  have convert_label (x : X) (F : Filter X) (hx : 𝓝 x = F) :
      num x = label F ⟨x, hx⟩ := by subst F; rfl
  let data := fun x ↦ (q x, R x, num x)
  have hi : Function.Injective data := by
    intro x y h
    obtain ⟨he, hr, hn⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have hxy := hclass he hr
    rw [convert_label x (𝓝 y) hxy] at hn
    exact congrArg Subtype.val (hinj (𝓝 y) hn)
  have : Finite (Quotient (homeoOrbitSetoid X)) := FinitelyManyOrbitsSpace.out
  have hw := aleph0_le_continuum.trans (cantor 𝔠).le
  refine (mk_le_of_injective hi).trans ?_
  simp only [mk_prod, mk_nat, lift_id, lift_aleph0, mk_set, lift_uzero]
  exact mul_le_of_le hw (mk_le_aleph0.trans hw) (mul_le_of_le hw
    (power_le_power_left two_ne_zero (mul_le_of_le aleph0_le_continuum hsize hsize)) hw)

end TopologyByExample.OrbitRestrictions
