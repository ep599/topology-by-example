/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CpCountability
public import TopologyByExample.Theorems.CpTransfers
public import TopologyByExample.Theorems.TinyBundle013
import Mathlib.Topology.MetricSpace.PiNat
import TopologyByExample.Theorems.CompactHausdorffCore

/-!
# Separable pointwise function spaces

A countable network for a coarser separable metrizable topology supplies
a separable family of continuous maps. Finite interpolation gives density
for the original pointwise function space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.PointwiseFunctionSpace

variable {X Y Z : Type*} [tx : TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull back a continuous function along a continuous map. -/
@[expose] def precomp (i : C(X, Z)) (f : PointwiseFunctionSpace Z Y) : PointwiseFunctionSpace X Y :=
  ⟨f.toContinuousMap.comp i⟩

/-- Pullback is continuous in the pointwise topology. -/
theorem continuous_precomp (i : C(X, Z)) : Continuous (precomp (Y := Y) i) :=
  continuous_induced_rng.mpr (continuous_pi fun x ↦ continuous_eval (i x))

/-- Pullback along a continuous surjection is an embedding. -/
theorem isEmbedding_precomp (q : C(X, Z)) (hq : Function.Surjective q) :
    IsEmbedding (precomp (Y := Y) q) := by
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let R : PointwiseFunctionSpace X Y → Z → Y := fun g z ↦ g.toFun (r z)
  have hR : Continuous R := continuous_pi fun z ↦ continuous_eval (r z)
  refine .of_comp (continuous_precomp q) hR ?_
  have eq : R ∘ precomp q = toFun := by
    funext g z
    exact congrArg g.toFun (hr z)
  rw [eq]
  exact isEmbedding_toFun

/-- For a quotient map and a Hausdorff target the pullback has closed image.
The functions in the image are precisely those constant on each fibre. -/
theorem isClosedEmbedding_precomp [T2Space Y] (q : C(X, Z)) (hq : IsQuotientMap q) :
    IsClosedEmbedding (precomp (Y := Y) q) := by
  refine ⟨isEmbedding_precomp q hq.surjective, isClosed_of_closure_subset ?_⟩
  intro g hg
  have hf (x y : X) (hxy : q x = q y) : g.toFun x = g.toFun y := by
    refine closure_minimal ?_ (isClosed_eq (continuous_eval x) (continuous_eval y)) hg
    rintro _ ⟨u, rfl⟩
    exact congrArg u.toFun hxy
  obtain ⟨r, hr⟩ := hq.surjective.hasRightInverse
  have eq : (g.toFun ∘ r) ∘ q = g.toFun := funext fun x ↦ hf _ _ (hr (q x))
  have hc : Continuous (g.toFun ∘ r) :=
    hq.continuous_iff.mpr (eq.symm ▸ g.toContinuousMap.continuous)
  exact ⟨⟨⟨_, hc⟩⟩, isEmbedding_toFun.injective eq⟩

/-- A continuous injection into a Tychonoff space yields a dense pullback family. -/
theorem denseRange_precomp [CompletelyRegularSpace Z] [T1Space Z] [PathPreconnectedSpace Y]
    (i : C(X, Z)) (hi : Function.Injective i) [Nonempty Y] :
    DenseRange (precomp (Y := Y) i) := by
  classical
  have : PathConnectedSpace Y := ⟨‹_›, PathPreconnectedSpace.joined⟩
  intro f
  refine mem_closure_iff.mpr fun U ho hu ↦ ?_
  obtain ⟨s, V, hv, hs⟩ := exists_finset_nhds (ho.mem_nhds hu)
  obtain ⟨g, hg⟩ := exists_interpolant (s.finite_toSet.image i)
    (Function.extend i f.toFun (fun _ ↦ Classical.arbitrary Y))
  refine ⟨_, hs (precomp i g) (fun x hx ↦ ?_), mem_range_self g⟩
  change g.toFun (i x) ∈ V x
  rw [hg (i x) (mem_image_of_mem _ hx), hi.extend_apply]
  exact mem_of_mem_nhds (hv x)

/-- The pointwise function space of a space with a separable compression into a
second countable path connected space is separable. -/
theorem separable (hm : SeparableCompression X)
    (hy : SecondCountableTopology Y) (hp : PathPreconnectedSpace Y) :
    SeparableSpace (PointwiseFunctionSpace X Y) := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
    have : Subsingleton (PointwiseFunctionSpace X Y) := isEmbedding_toFun.injective.subsingleton
    infer_instance
  | inr h =>
    suffices ∀ {W : Type _} [TopologicalSpace W] [MetrizableSpace W] [SeparableSpace W]
        (i : C(X, W)),
        Function.Bijective i → SeparableSpace (PointwiseFunctionSpace X Y) by
      obtain ⟨t, ht, hmt, hst⟩ := hm.exists_topology
      exact @this X t hmt hst
        (@ContinuousMap.mk X X tx t id (@continuous_id_of_le X tx t ht))
        Function.bijective_id
    intro W _ _ _ i hi
    let := TopologicalSpace.metrizableSpaceMetric W
    have := UniformSpace.secondCountable_of_separable W
    have := CountableKNetwork.of_secondCountable (X := W)
    have := countableNetwork (CountableKNetwork.network (X := W)) hy
    have := CountableNetwork.hereditarilySeparable (X := PointwiseFunctionSpace W Y)
    have := CompactHausdorff.hereditarilySeparable_separable (X := PointwiseFunctionSpace W Y)
    exact (denseRange_precomp i hi.injective).separableSpace (continuous_precomp i)

/-- A countable dense family separates points whenever the whole space does.
Its evaluations supply a separable metrizable compression of the domain. -/
theorem compression_or_totallyPathDisconnected (hx : CompletelyRegularSpace X) (ht : T1Space X)
    (hm : MetrizableSpace Y) (hy : SecondCountableTopology Y)
    (h : SeparableSpace (PointwiseFunctionSpace X Y)) :
    SeparableCompression X ∨ TotallyPathDisconnectedSpace Y := by
  classical
  refine or_iff_not_imp_right.mpr fun hp ↦ ?_
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense (PointwiseFunctionSpace X Y)
  have : Countable D := hd.to_subtype
  let e (x : X) (g : D) := g.val.toFun x
  have he : Continuous e := continuous_pi fun g ↦ g.val.toContinuousMap.continuous
  have hi : Function.Injective e := by
    intro x y heq
    have hh : evaluation Y x = evaluation Y y := by
      apply isEmbedding_toFun.injective
      exact hdense.denseRange_subtypeVal.equalizer (continuous_eval x) (continuous_eval y)
        (funext fun g ↦ congrFun heq g)
    exact (isInducing_evaluation hp).injective hh
  let := TopologicalSpace.metrizableSpaceMetric Y
  let := Encodable.ofCountable D
  let := PiCountable.metricSpace (F := fun _ : D ↦ Y)
  let t := TopologicalSpace.induced e inferInstance
  have hle : tx ≤ t := continuous_iff_le_induced.mp he
  let := tx
  refine ⟨⟨t, hle, ?_⟩⟩
  let : TopologicalSpace X := t
  have hE : IsEmbedding e := ⟨⟨rfl⟩, hi⟩
  have := hE.isInducing.secondCountableTopology
  exact ⟨hE.metrizableSpace, inferInstance⟩

end TopologyByExample.PointwiseFunctionSpace
