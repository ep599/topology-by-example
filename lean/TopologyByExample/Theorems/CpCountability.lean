/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CpTightness
public import TopologyByExample.Theorems.Networks
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Countability properties for the pointwise topology

Finite sets determine the basic neighbourhoods. For a target containing a path,
the topology of a completely regular domain is recovered by evaluation in the
second iterate of the pointwise function space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.PointwiseFunctionSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A countable network on the domain and a countable base on the target
give a countable network for the pointwise topology. -/
theorem countableNetwork (hX : CountableNetwork X) (hY : SecondCountableTopology Y) :
    CountableNetwork (PointwiseFunctionSpace X Y) := by
  classical
  obtain ⟨N, hN, hn⟩ := hX.out
  obtain ⟨B, hB, -, hb⟩ := exists_countable_basis Y
  have : Countable N := hN.to_subtype
  have : Countable B := hB.to_subtype
  let T (F : Finset (N × B)) := {f : PointwiseFunctionSpace X Y |
    ∀ p ∈ F, MapsTo f.toFun p.1.val p.2.val}
  refine ⟨range T, countable_range _, fun f U ho hu ↦ ?_⟩
  obtain ⟨s, V, hv, hs⟩ := exists_finset_nhds (ho.mem_nhds hu)
  have aux (x : s) : ∃ p : N × B, x.val ∈ p.1.val ∧
      MapsTo f.toFun p.1.val p.2.val ∧ p.2.val ⊆ V x := by
    obtain ⟨b, hbb, hxb, hsub⟩ := hb.mem_nhds_iff.mp (hv x)
    obtain ⟨n, hnn, hxn, hnsub⟩ := hn x.val _ ((hb.isOpen hbb).preimage
      f.toContinuousMap.continuous) hxb
    exact ⟨(⟨n, hnn⟩, ⟨b, hbb⟩), hxn, hnsub, hsub⟩
  choose p hp hf hsub using aux
  let F := Finset.univ.image p
  refine ⟨_, mem_range_self F, ?_, fun g hg ↦ hs g fun x hx ↦ ?_⟩
  · intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    exact hf x
  · let i : s := ⟨x, hx⟩
    exact hsub i (hg (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i)) (hp i))

/-- Evaluation as a point of the iterated function space. -/
@[expose] def evaluation (Y : Type*) [TopologicalSpace Y] (x : X) :
    PointwiseFunctionSpace (PointwiseFunctionSpace X Y) Y :=
  ⟨⟨fun f ↦ f.toFun x, continuous_eval x⟩⟩

/-- A completely regular topology is induced by evaluation against continuous
maps to any T₁ space containing a nonconstant path. -/
theorem isInducing_evaluation [CompletelyRegularSpace X] [T1Space Y]
    (hp : ¬TotallyPathDisconnectedSpace Y) :
    IsInducing (evaluation (X := X) Y) := by
  rw [totallyPathDisconnectedSpace_iff] at hp
  push Not at hp
  obtain ⟨a, b, ⟨p⟩, hab⟩ := hp
  have he : Continuous (evaluation (X := X) Y) :=
    continuous_induced_rng.mpr (continuous_pi fun f ↦ f.toContinuousMap.continuous)
  refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (tendsto_iff_comap.mp (he.tendsto x)) (fun U hu ↦ ?_)
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨g, hg, h⟩ := exists_path_interpolant p (finite_singleton x) ho
    (singleton_subset_iff.mpr hx)
  have hn : g.toFun x ≠ b := (hg x rfl).symm ▸ hab
  have hn' : {k : PointwiseFunctionSpace (PointwiseFunctionSpace X Y) Y | k.toFun g ≠ b} ∈
      𝓝 (evaluation Y x) :=
    (isClosed_singleton.isOpen_compl.preimage (continuous_eval g)).mem_nhds hn
  exact mem_comap.mpr ⟨_, hn', fun z hz ↦ hV (by_contra fun hne ↦ hz (h z hne))⟩

/-- Countable networks pass back to completely regular domains by the second iterate. -/
theorem reflectCountableNetwork (hx : CompletelyRegularSpace X) (hy : T1Space Y)
    (hb : SecondCountableTopology Y) (h : CountableNetwork (PointwiseFunctionSpace X Y)) :
    CountableNetwork X ∨ TotallyPathDisconnectedSpace Y := by
  refine or_iff_not_imp_right.mpr fun hp ↦ ?_
  have := countableNetwork h hb
  exact CountableNetwork.of_isInducing (isInducing_evaluation hp)

/-- A countable domain and a first countable target give a first countable space. -/
theorem firstCountable (hx : Countable X) (hy : FirstCountableTopology Y) :
    FirstCountableTopology (PointwiseFunctionSpace X Y) :=
  isEmbedding_toFun.firstCountableTopology

/-- With a countable domain metrizability passes from the target. -/
theorem metrizable (hx : Countable X) (hy : MetrizableSpace Y) :
    MetrizableSpace (PointwiseFunctionSpace X Y) := by
  let := Encodable.ofCountable X
  let := TopologicalSpace.metrizableSpaceMetric Y
  let := PiCountable.metricSpace (F := fun _ : X ↦ Y)
  exact isEmbedding_toFun.metrizableSpace

/-- First countability detects countability of a Tychonoff domain when the target
is T₁ and contains a nonconstant path. -/
theorem countable_or_totallyPathDisconnected (hx : CompletelyRegularSpace X) (ht : T1Space X)
    (hy : T1Space Y) (h : FirstCountableTopology (PointwiseFunctionSpace X Y)) :
    Countable X ∨ TotallyPathDisconnectedSpace Y := by
  classical
  refine or_iff_not_imp_right.mpr fun hp ↦ ?_
  rw [totallyPathDisconnectedSpace_iff] at hp
  push Not at hp
  obtain ⟨a, b, ⟨p⟩, hab⟩ := hp
  let c : PointwiseFunctionSpace X Y := ⟨ContinuousMap.const X a⟩
  obtain ⟨N, hN⟩ := (𝓝 c).exists_antitone_basis
  choose s V hv hs using fun n ↦ exists_finset_nhds (hN.mem n)
  suffices he : (univ : Set X) ⊆ ⋃ n, (s n : Set X) from
    countable_univ_iff.mp ((countable_iUnion fun n ↦ (s n).countable_toSet).mono he)
  intro x _
  by_contra hn
  have hsub (n : ℕ) : (s n : Set X) ⊆ {x}ᶜ := fun y hy he ↦
    hn (mem_iUnion.mpr ⟨n, (show y = x from he) ▸ hy⟩)
  have hu : {g : PointwiseFunctionSpace X Y | g.toFun x ≠ b} ∈ 𝓝 c :=
    (isClosed_singleton.isOpen_compl.preimage (continuous_eval x)).mem_nhds hab
  obtain ⟨n, hn⟩ := hN.mem_iff.mp hu
  obtain ⟨g, hg, he⟩ := exists_path_interpolant p (s n).finite_toSet
    isClosed_singleton.isOpen_compl (hsub n)
  have hgN : g ∈ N n := hs n g fun y hy ↦ by
    rw [hg y hy]
    exact mem_of_mem_nhds (hv n y)
  exact hn hgN (he x (not_not.mpr rfl))

end TopologyByExample.PointwiseFunctionSpace
