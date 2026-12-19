/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.SingularHomologyMayerVietoris
import all TopologyByExample.Theorems.CWHopf

/-!
# Reduction modulo a positive integer in two consecutive acyclic degrees

Lift a cycle to integral chains. Its boundary is an integer multiple of an integral cycle.
Fill this smaller cycle to correct the lift, then reduce an integral filling.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

namespace TopologyByExample.CWComplexes

variable {X : Type*} [TopologicalSpace X]

private theorem reduce_multiple (p n : ℕ) (c : ConcreteChain ℤ X n) :
    reduce p n (p • c) = 0 := by
  rw [map_nsmul]
  ext s
  rw [Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

/-- Vanishing of integral homology in two consecutive positive degrees implies vanishing
of homology modulo any positive integer in the higher degree. -/
public theorem mod_vanish_of_integral_vanish (p m : ℕ) (hp : p ≠ 0)
    [Subsingleton (SingularHomology ℤ X (m + 1))]
    [Subsingleton (SingularHomology ℤ X (m + 2))] :
    Subsingleton (SingularHomology (ZMod p) X (m + 2)) := by
  have hz (z : ConcreteHSucc (ZMod p) X (m + 1)) : z = 0 := by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, rfl⟩ := reduce_onto p _ a
    have hv := LinearMap.mem_ker.mp ha
    rw [reduce_d] at hv
    obtain ⟨y, hy⟩ := reduce_ker p _ _ hv
    have hc : concreteBoundary ℤ X m y = 0 := by
      apply nsmul_right_injective hp
      change p • concreteBoundary ℤ X m y = p • (0 : ConcreteChain ℤ X m)
      rw [← map_nsmul, ← hy, smul_zero]
      exact LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary ℤ X m) x
    obtain ⟨u, hu⟩ := concrete_boundary_exists y hc
    obtain ⟨v, hv⟩ := concrete_boundary_exists (x - p • u)
      (by rw [map_sub, map_nsmul, hu, hy, sub_self])
    apply (concreteHSucc_mk_eq_iff (ZMod p) (m + 1) _ 0).mpr
    refine ⟨reduce p _ v, ?_⟩
    rw [reduce_d, hv, map_sub, reduce_multiple, sub_zero, ZeroMemClass.coe_zero, sub_zero]
  have : Subsingleton (ConcreteHSucc (ZMod p) X (m + 1)) :=
    ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  exact (singularHomologySuccEquivConcrete (ZMod p) X (m + 1)).toEquiv.subsingleton

end TopologyByExample.CWComplexes
