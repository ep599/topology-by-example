/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.Connectedness
public import TopologyByExample.Theorems.CpTightness
public import TopologyByExample.Theorems.PolishSpacesProperties
public import TopologyByExample.Theorems.SmallClasses
public import TopologyByExample.Theorems.CpInterpolation
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Pointwise operations and category

The pointwise topology preserves group structures and contractions. An infinite
compact subspace of the domain obstructs second category when continuous scalar
tests on the target can be unbounded.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

public noncomputable section

open Set Topology

namespace TopologyByExample.PointwiseFunctionSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A discrete domain gives the full product. -/
def discreteHomeomorph [DiscreteTopology X] : PointwiseFunctionSpace X Y ≃ₜ (X → Y) where
  toFun := toFun
  invFun f := ⟨⟨f, continuous_of_discreteTopology⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isEmbedding_toFun.continuous
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Continuous real functions on the discrete naturals are arbitrary real sequences. -/
theorem realSequences : Nonempty (PointwiseFunctionSpace ℕ ℝ ≃ₜ (ℕ → ℝ)) :=
  ⟨discreteHomeomorph⟩

/-- Continuous functions into a topological group form a topological group
under pointwise operations. -/
theorem admitsGroup (hy : AdmitsTopologicalGroupStructure Y) :
    AdmitsTopologicalGroupStructure (PointwiseFunctionSpace X Y) := by
  obtain ⟨grp, top⟩ := hy.out
  let e : PointwiseFunctionSpace X Y ≃ C(X, Y) :=
    ⟨toContinuousMap, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let := e.group
  refine ⟨‹Group (PointwiseFunctionSpace X Y)›, ?_⟩
  exact {
    continuous_mul := continuous_induced_rng.mpr (continuous_pi fun x ↦
      ((continuous_eval x).comp continuous_fst).mul ((continuous_eval x).comp continuous_snd))
    continuous_inv := continuous_induced_rng.mpr (continuous_pi fun x ↦ (continuous_eval x).inv)
  }

/-- Postcomposing with a contraction of the target contracts the function space. -/
theorem contractible (hy : ContractibleSpace Y) :
    ContractibleSpace (PointwiseFunctionSpace X Y) := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic Y
  let F (p : unitInterval × PointwiseFunctionSpace X Y) : PointwiseFunctionSpace X Y :=
    ⟨⟨fun x ↦ H (p.1, p.2.toFun x),
      H.continuous.comp (continuous_const.prodMk p.2.toContinuousMap.continuous)⟩⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨ContinuousMap.const X b⟩,
    ⟨⟨⟨F, ?_⟩, ?_, ?_⟩⟩⟩
  · exact continuous_induced_rng.mpr (continuous_pi fun x ↦ H.continuous.comp
      (continuous_fst.prodMk ((continuous_eval x).comp continuous_snd)))
  · exact fun f ↦ isEmbedding_toFun.injective (funext fun x ↦ H.map_zero_left (f.toFun x))
  · exact fun f ↦ isEmbedding_toFun.injective (funext fun x ↦ H.map_one_left (f.toFun x))

/-- With a path connected target and a Tychonoff domain, second category
forces either all compact subsets of the domain to be finite or all real
continuous functions on the target to be bounded. -/
theorem anticompact_or_pseudocompact (hx : CompletelyRegularSpace X) (ht : T1Space X)
    (hy : PathPreconnectedSpace Y) (h : ¬IsMeagre (univ : Set (PointwiseFunctionSpace X Y))) :
    AnticompactSpace X ∨ PseudocompactSpace Y := by
  classical
  refine or_iff_not_imp_left.mpr fun hk ↦ ?_
  rw [anticompactSpace_iff] at hk
  push Not at hk
  obtain ⟨K, hc, hi⟩ := hk
  refine ⟨fun u ↦ ?_⟩
  let A (n : ℕ) := ⋂ x ∈ K, {f : PointwiseFunctionSpace X Y | |u (f.toFun x)| ≤ n}
  have hcl (n : ℕ) : IsClosed (A n) := isClosed_biInter fun x _ ↦
    isClosed_le (u.continuous.comp (continuous_eval x)).abs continuous_const
  have hcvr : (univ : Set (PointwiseFunctionSpace X Y)) ⊆ ⋃ n, A n := by
    intro f _
    obtain ⟨b, hb⟩ := (hc.image (u.continuous.comp f.toContinuousMap.continuous).abs).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr fun x hK ↦ (hb (mem_image_of_mem _ hK)).trans hn⟩
  obtain ⟨n, f, hf⟩ : ∃ n, (interior (A n)).Nonempty := by
    by_contra! he
    exact h ((isMeagre_iUnion fun n ↦
      ((hcl n).isNowhereDense_iff.mpr (he n)).isMeagre).mono hcvr)
  obtain ⟨s, V, hv, hs⟩ := exists_finset_nhds (mem_interior_iff_mem_nhds.mp hf)
  obtain ⟨x, hK, hxs⟩ := hi.exists_notMem_finset s
  have hu (y : Y) : |u y| ≤ n := by
    have : PathConnectedSpace Y := ⟨⟨y⟩, hy.joined⟩
    obtain ⟨g, hg⟩ := exists_interpolant (s.finite_toSet.insert x)
      (Function.update f.toFun x y)
    have hgA : g ∈ A n := hs g fun z hz ↦ by
      rw [hg z (Or.inr hz), Function.update_of_ne (show z ≠ x from
        fun e ↦ hxs (e ▸ hz))]
      exact mem_of_mem_nhds (hv z)
    have := mem_iInter₂.mp hgA x hK
    simpa only [mem_ofPred_eq, hg x (Or.inl rfl), Function.update_self] using this
  exact ⟨⟨n, fun _ ⟨y, he⟩ ↦ he ▸ (abs_le.mp (hu y)).2⟩,
    ⟨-(n : ℝ), fun _ ⟨y, he⟩ ↦ he ▸ (abs_le.mp (hu y)).1⟩⟩

end TopologyByExample.PointwiseFunctionSpace
