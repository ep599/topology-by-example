/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Infinite-order eigenvalues in connected sets of unitary matrices

The identity is the only unitary matrix with its trace. A connected family containing it
and at least one other matrix has uncountably many traces. Only countably many can be sums
of roots of unity.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Matrix Set
open scoped ComplexOrder

namespace TopologyByExample.CompactGroup

private theorem countable_torsion : {z : ℂ | IsOfFinOrder z}.Countable := by
  classical
  refine (countable_iUnion fun n : ℕ ↦
    (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.countable).mono ?_
  intro z hz
  obtain ⟨n, hn, he⟩ := IsOfFinOrder.exists_pow_eq_one hz
  exact mem_iUnion.mpr ⟨n, (Polynomial.mem_nthRootsFinset hn _).mpr he⟩

private theorem countable_torsion_sums :
    {z : ℂ | ∃ L : Multiset ℂ, (∀ w ∈ L, IsOfFinOrder w) ∧ L.sum = z}.Countable := by
  have : Countable {z : ℂ // IsOfFinOrder z} := countable_torsion.to_subtype
  refine (countable_range fun L : Multiset {z : ℂ // IsOfFinOrder z} ↦
    (L.map Subtype.val).sum).mono ?_
  rintro _ ⟨L, hL, rfl⟩
  refine ⟨L.attach.map fun z : {w // w ∈ L} ↦ ⟨z.val, hL z.val z.property⟩, ?_⟩
  simp only [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.attach_map_val L)

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem eq_one_of_trace (U : unitaryGroup n ℂ)
    (h : U.val.trace = (1 : Matrix n n ℂ).trace) : U = 1 := by
  apply Subtype.ext
  change U.val = 1
  apply sub_eq_zero.mp
  rw [← trace_conjTranspose_mul_self_eq_zero_iff]
  have hu : U.valᴴ * U.val = 1 := U.property.1
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hu, mul_one, one_mul,
    trace_sub, trace_sub, trace_sub, trace_conjTranspose, h, ← trace_conjTranspose,
    conjTranspose_one, sub_self]

open scoped Matrix.Norms.L2Operator in
private theorem exists_eigenpair_of_root {U : unitaryGroup n ℂ} {z : ℂ}
    (hz : z ∈ U.val.charpoly.roots) (ht : ¬ IsOfFinOrder z) :
    ∃ (w : Circle) (v : n → ℂ), ¬ IsOfFinOrder w ∧ v ≠ 0 ∧ U.val *ᵥ v = (w : ℂ) • v := by
  have hr := (Polynomial.mem_roots (charpoly_monic U.val).ne_zero).mp hz
  have hs := mem_spectrum_of_isRoot_charpoly hr
  have he : Module.End.HasEigenvalue U.val.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin]
    exact hr
  obtain ⟨v, hv, hv0⟩ := he.exists_hasEigenvector
  let w : Circle := ⟨z, spectrum.subset_circle_of_unitary U.property hs⟩
  refine ⟨w, v, fun hw ↦ ht ?_, hv0, Module.End.mem_eigenspace_iff.mp hv⟩
  obtain ⟨n, hn, he⟩ := hw.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  change Circle.coeHom w ^ n = 1
  rw [← map_pow, he, map_one]

/-- A family of unitary matrices varying continuously on a preconnected set and attaining
both the identity and another matrix has an eigenvalue of infinite order somewhere there. -/
public theorem exists_infinite_eigenvalue {X : Type*} [TopologicalSpace X]
    (ρ : X → unitaryGroup n ℂ) (hc : Continuous ρ) {s : Set X} (hs : IsPreconnected s)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hua : ρ a = 1) (hub : ρ b ≠ 1) :
    ∃ x ∈ s, ∃ (w : Circle) (v : n → ℂ),
      ¬ IsOfFinOrder w ∧ v ≠ 0 ∧ (ρ x).val *ᵥ v = (w : ℂ) • v := by
  by_contra h
  have hfinite (x : X) (hx : x ∈ s) :
      ∀ z ∈ (ρ x).val.charpoly.roots, IsOfFinOrder z := by
    intro z hz
    by_contra hne
    exact h ⟨x, hx, exists_eigenpair_of_root hz hne⟩
  let t (x : X) := (ρ x).val.trace
  have htc : Continuous t := hc.subtypeVal.matrix_trace
  have hcount : (t '' s).Countable := by
    refine countable_torsion_sums.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hfinite x hx, (trace_eq_sum_roots_charpoly _).symm⟩
  have he := hcount.isTotallyDisconnected _ Subset.rfl (hs.image t htc.continuousOn)
  have hba : t b = t a := he (mem_image_of_mem t hb) (mem_image_of_mem t ha)
  change (ρ b).val.trace = (ρ a).val.trace at hba
  rw [hua] at hba
  exact hub (eq_one_of_trace _ hba)

end TopologyByExample.CompactGroup
