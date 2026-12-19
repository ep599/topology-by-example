/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.PolishSpacesProperties
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TopologyByExample.Theorems.CWComplexExclusions
import TopologyByExample.Theorems.LightDimension

/-!
# Dimension and kernels of unitary representations

The cosets of a unitary kernel are the fibres of a continuous map to a finite cube,
and this property is preserved by finite intersections. On an infinite-dimensional
compact group such a map cannot be light, so the kernel is not totally disconnected.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Matrix Set Topology

namespace TopologyByExample.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The left cosets of the subgroup are the fibres of a continuous map into a finite cube. -/
public def FiniteCubeFibres (H : Subgroup G) : Prop :=
  ∃ ι : Type, Finite ι ∧ ∃ f : C(G, ι → unitInterval), ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H

namespace FiniteCubeFibres

variable {H K : Subgroup G}

/-- The whole group has just one coset. -/
public theorem top : FiniteCubeFibres (⊤ : Subgroup G) :=
  ⟨Empty, inferInstance, ContinuousMap.const G 0, fun _ _ ↦
    iff_of_true rfl (Subgroup.mem_top _)⟩

/-- Pairing two cube maps amounts to taking the intersection of their subgroups. -/
public theorem inf (hH : FiniteCubeFibres H) (hK : FiniteCubeFibres K) :
    FiniteCubeFibres (H ⊓ K) := by
  obtain ⟨ι, hι, f, hf⟩ := hH
  obtain ⟨κ, hκ, g, hg⟩ := hK
  let u (x : G) := Sum.elim (f x) (g x)
  have hu : Continuous u := by
    apply continuous_pi
    rintro (i | j)
    · exact (continuous_apply i).comp f.continuous
    · exact (continuous_apply j).comp g.continuous
  refine ⟨ι ⊕ κ, inferInstance, ⟨u, hu⟩, fun x y ↦ ?_⟩
  change u x = u y ↔ x⁻¹ * y ∈ H ∧ x⁻¹ * y ∈ K
  rw [← hf, ← hg]
  constructor
  · exact fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i), funext fun j ↦ congrFun h (.inr j)⟩
  · rintro ⟨h, k⟩
    unfold u
    rw [h, k]

/-- The real and imaginary parts of the matrix entries give coordinates for a unitary
representation, and the sigmoid embeds the real line into the unit interval. -/
public theorem ker {n : ℕ} (ρ : G →* unitaryGroup (Fin n) ℂ) (hc : Continuous ρ) :
    FiniteCubeFibres ρ.ker := by
  let u (x : G) (p : Fin n × Fin n × Bool) : unitInterval :=
    unitInterval.sigmoid (if p.2.2 then ((ρ x).val p.1 p.2.1).re else ((ρ x).val p.1 p.2.1).im)
  have hu : Continuous u := by
    apply continuous_pi
    rintro ⟨i, j, _ | _⟩
    · exact unitInterval.continuous_sigmoid.comp
        (Complex.continuous_im.comp (hc.subtypeVal.matrix_elem i j))
    · exact unitInterval.continuous_sigmoid.comp
        (Complex.continuous_re.comp (hc.subtypeVal.matrix_elem i j))
  refine ⟨_, inferInstanceAs (Finite (Fin n × Fin n × Bool)), ⟨u, hu⟩, fun x y ↦ ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  constructor
  · intro h
    apply Subtype.ext
    refine Matrix.ext fun i j ↦ Complex.ext ?_ ?_
    · exact unitInterval.sigmoid_injective (congrFun h (i, j, true))
    · exact unitInterval.sigmoid_injective (congrFun h (i, j, false))
  · intro h
    change u x = u y
    unfold u
    rw [h]

/-- A subgroup distinguished by cube coordinates is closed. -/
public theorem isClosed (hH : FiniteCubeFibres H) : IsClosed (H : Set G) := by
  obtain ⟨_, _, f, hf⟩ := hH
  have he : (H : Set G) = {y | f 1 = f y} := by
    ext y
    change y ∈ H ↔ f 1 = f y
    rw [hf, inv_one, one_mul]
  rw [he]
  exact isClosed_eq continuous_const f.continuous

/-- A totally disconnected subgroup represented by finite cube coordinates bounds the
dimension of the whole compact Hausdorff group. -/
public theorem finiteDimensional [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hH : FiniteCubeFibres H) [TotallyDisconnectedSpace H] : FiniteDimensionalSpace G := by
  obtain ⟨ι, hι, f, hf⟩ := hH
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let g : C(G, Fin (Fintype.card ι) → unitInterval) :=
    ⟨fun x i ↦ f x (e.symm i), continuous_pi fun i ↦
      (continuous_apply (e.symm i)).comp f.continuous⟩
  obtain ⟨d, hd⟩ := (CWComplexes.finiteDimensional_fin_unitInterval (Fintype.card ι)).out
  refine ⟨d, MonotoneLight.coveringDimLe_of_light g ?_ hd⟩
  intro b s hs hconn x hx y hy
  have hsub : (fun z ↦ x⁻¹ * z) '' s ⊆ (H : Set G) := by
    rintro _ ⟨z, hz, rfl⟩
    apply (hf _ _).mp
    funext i
    have h : g x = g z := (show g x = b from hs hx).trans (show g z = b from hs hz).symm
    have he := congrFun h (e i)
    change f x (e.symm (e i)) = f z (e.symm (e i)) at he
    rwa [e.symm_apply_apply] at he
  have he := totallyDisconnectedSpace_subtype_iff.mp
    (show TotallyDisconnectedSpace H from inferInstance) _ hsub
    (hconn.image _ (continuous_const.mul continuous_id).continuousOn)
  exact mul_left_cancel (he (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

end FiniteCubeFibres

end TopologyByExample.CompactGroup
