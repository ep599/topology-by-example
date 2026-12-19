/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Logic.Small.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.UrysohnsLemma

/-!
# Small quotients of compact groups

The right translates of a continuous real function on a compact group form a compact metric
space in the uniform metric. The translation action on this orbit therefore has a small
permutation group. With a suitable choice of function, the kernel of this action omits any
prescribed nonidentity element.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set

noncomputable section

namespace TopologyByExample.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def shift (f : C(G, ℝ)) (a : G) : C(G, ℝ) :=
  ⟨fun x ↦ f (x * a), f.continuous.comp (continuous_mul_const a)⟩

private theorem continuous_shift (f : C(G, ℝ)) : Continuous (shift f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp (continuous_snd.mul continuous_fst))

private theorem shift_mul (f : C(G, ℝ)) (a b : G) :
    shift (shift f b) a = shift f (a * b) :=
  ContinuousMap.ext fun x ↦ congrArg f (mul_assoc x a b)

private def onOrbit (f : C(G, ℝ)) (a : G) (u : range (shift f)) : range (shift f) :=
  ⟨shift u.val a, by
    obtain ⟨b, hb⟩ := u.property
    exact ⟨a * b, by rw [← shift_mul, hb]⟩⟩

private theorem onOrbit_one (f : C(G, ℝ)) (u : range (shift f)) : onOrbit f 1 u = u :=
  Subtype.ext (ContinuousMap.ext fun x ↦ congrArg u.val (mul_one x))

private theorem onOrbit_mul (f : C(G, ℝ)) (a b : G) (u : range (shift f)) :
    onOrbit f a (onOrbit f b u) = onOrbit f (a * b) u :=
  Subtype.ext (shift_mul u.val a b)

private def orbitAction (f : C(G, ℝ)) : G →* Equiv.Perm (range (shift f)) where
  toFun a :=
    { toFun := onOrbit f a
      invFun := onOrbit f a⁻¹
      left_inv := fun u ↦ by rw [onOrbit_mul, inv_mul_cancel, onOrbit_one]
      right_inv := fun u ↦ by rw [onOrbit_mul, mul_inv_cancel, onOrbit_one] }
  map_one' := Equiv.ext (onOrbit_one f)
  map_mul' a b := Equiv.ext fun u ↦ (onOrbit_mul f a b u).symm

/-- Each nonidentity point of a compact Hausdorff group survives in a compact Hausdorff
quotient whose underlying set has a copy in the lowest universe. -/
public theorem exists_small_quotient [T2Space G] [CompactSpace G] (x : G) (hx : x ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ IsClosed (N : Set G) ∧ Small.{0} (G ⧸ N) ∧ x ∉ N := by
  obtain ⟨f, hx0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hx)
  let X := range (shift f)
  let ρ := orbitAction f
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_range (continuous_shift f))
  have : Nonempty X := ⟨⟨_, mem_range_self 1⟩⟩
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  have : Small.{0} X := small_of_injective he.injective
  have : Small.{0} (Equiv.Perm X) :=
    small_of_injective (f := fun p : Equiv.Perm X ↦ (p : X → X)) fun _ _ h ↦
      Equiv.ext (congrFun h)
  refine ⟨ρ.ker, inferInstance, ?_, small_of_injective (QuotientGroup.kerLift_injective ρ), ?_⟩
  · have hker : (ρ.ker : Set G) = ⋂ u : X, {a : G | onOrbit f a u = u} := by
      ext a
      rw [Set.mem_iInter]
      exact ⟨fun ha u ↦ DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) u, fun ha ↦
        MonoidHom.mem_ker.mpr (Equiv.ext ha)⟩
    rw [hker]
    exact isClosed_iInter fun u ↦
      isClosed_eq ((continuous_shift u.val).subtype_mk _) continuous_const
  · intro hxk
    let u : X := ⟨shift f 1, mem_range_self _⟩
    have h : onOrbit f x u = u := DFunLike.congr_fun (MonoidHom.mem_ker.mp hxk) u
    have hu := congrArg (fun w : X ↦ w.val 1) h
    change f (1 * x * 1) = f (1 * 1) at hu
    rw [one_mul, mul_one, mul_one] at hu
    exact zero_ne_one (((hx0 (mem_singleton x)).symm.trans hu).trans (h1 (mem_singleton 1)))

end TopologyByExample.CompactGroup
