/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TopologyByExample.Theorems.CWComplexProperties
import TopologyByExample.Theorems.SingularHomologyHurewicz

/-!
# Sections of abelian coverings

The monodromy of a quotient covering with commutative structure group defines a
homomorphism from the fundamental group to that group. Vanishing of first integral
homology makes this map trivial, so the identity of the base lifts to a section.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology

namespace TopologyByExample

variable {X E G : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [CommGroup G] [MulAction G E] {p : E → X}

/-- A quotient covering by an abelian group admits a continuous section over a
path-connected, locally path-connected space with vanishing integral first homology. -/
public theorem section_of_trivialFirstHomology [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [h : TrivialFirstHomologySpace X]
    (hp : IsQuotientCoveringMap p G) : ∃ s : C(X, E), ∀ x, p (s x) = x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨u, hu⟩ := hp.surjective x
  let e : p ⁻¹' {x} := ⟨u, hu⟩
  let M := hp.isCoveringMap.monodromyPerm x
  choose a ha using fun γ ↦ hp.exists_toPermFiber_eq e (M γ e)
  let χ : FundamentalGroup X x →* G :=
    { toFun := a
      map_one' := hp.toPermFiber_ext x e (by rw [ha, map_one, map_one])
      map_mul' := fun γ δ ↦ hp.toPermFiber_ext x e (by
        rw [ha, map_mul, Equiv.Perm.mul_apply, ← ha δ,
          ← Equiv.Perm.mul_apply,
          (hp.commute_monodromyPerm_toPermFiber (γ := γ) (g := a δ)).eq,
          Equiv.Perm.mul_apply, ← ha γ, mul_comm, map_mul]
        rfl) }
  have : Subsingleton (SingularHomology ℤ X 1) := h.out
  have : Subsingleton (Multiplicative (SingularHomology ℤ X 1)) :=
    Equiv.subsingleton Multiplicative.toAdd
  have : Subsingleton (Group.Abelianization (FundamentalGroup X x)) :=
    (hurewiczH1 x).toEquiv.subsingleton
  have hχ (γ : FundamentalGroup X x) : a γ = 1 := by
    change χ γ = 1
    rw [← Group.Abelianization.lift_apply_of, Subsingleton.elim (Group.Abelianization.of γ) 1,
      map_one]
  suffices hmap : (FundamentalGroup.map (ContinuousMap.id X) x).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hu).range by
    obtain ⟨s, ⟨-, hsec⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
      (a₀ := x) (f := ContinuousMap.id X) hu hmap
    exact ⟨s, fun y ↦ congrFun hsec y⟩
  rw [← hp.ker_monodromyPerm e]
  intro γ _
  change FundamentalGroup X x at γ
  apply DFunLike.ext'
  apply (hp.monodromy_eq_id_iff e).mpr
  change M γ e = e
  rw [← ha γ, hχ, map_one, Equiv.Perm.one_apply]

end TopologyByExample
