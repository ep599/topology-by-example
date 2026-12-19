/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.Consolidated.FreeGroups
public import TopologyByExample.Theorems.MarkovFreeGenerators

/-!
# Markov free topological groups on Tychonoff spaces

Both the free and the free abelian group with the finest group topology making the
generator map continuous are Hausdorff. In each case the group contains a closed
copy of the space of generators. The proofs use the same test for both constructions,
by interpolation into the step functions with values in the respective abstract
group on a countable alphabet.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver.
-/

public section

open Set Topology Multiplicative

namespace TopologyByExample

open MarkovFree OpenProblems.Solutions.TbeOp3572.StepGroup

universe u v

variable {X : Type u}

namespace FreeTopGroup

/-- The letters generate the free group algebraically. -/
theorem closure_range_ι : Subgroup.closure (range (ι : X → FreeTopGroup X)) = ⊤ :=
  FreeGroup.closure_range_of X

instance [TopologicalSpace X] [CompactSpace X] : SigmaCompactSpace (FreeTopGroup X) :=
  sigmaCompactSpace_of_compact_generators closure_range_ι continuous_ι

variable [TopologicalSpace X] [T35Space X]

/-- The free topological group on a Tychonoff space is Hausdorff. -/
instance (priority := low) instT2SpaceOfT35Space : T2Space (FreeTopGroup X) := by
  refine t2Space_of_step_lifts closure_range_ι (ι : ℕ → FreeTopGroup ℕ) ?_ ?_
  · exact fun f ↦ ⟨lift f, lift_ι f⟩
  exact fun f hf ↦ ⟨lift f, continuous_lift hf, lift_ι f⟩

/-- The generator map into the free topological group is a closed embedding. -/
theorem isClosedEmbedding_ι : IsClosedEmbedding (ι : X → FreeTopGroup X) := by
  apply isClosedEmbedding_of_real_lifts closure_range_ι continuous_ι ι_injective
  intro f hf
  refine ⟨lift (ofAdd ∘ f), continuous_lift (continuous_ofAdd.comp hf), fun x ↦ ?_⟩
  rw [lift_ι]
  rfl

/-- Markov's free topological group on a Tychonoff space contains a closed copy of
its generators and satisfies the universal property for arbitrary topological groups. -/
theorem markov :
    IsTopologicalGroup (FreeTopGroup X) ∧ T2Space (FreeTopGroup X) ∧
      IsClosedEmbedding (ι : X → FreeTopGroup X) ∧
      ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H],
        ∀ f : X → H, Continuous f →
          ∃! φ : FreeTopGroup X →* H, Continuous φ ∧ ∀ x, φ (ι x) = f x := by
  refine ⟨inferInstance, inferInstance, isClosedEmbedding_ι, fun H _ _ _ f hf ↦ ?_⟩
  exact ⟨lift f, ⟨continuous_lift hf, lift_ι f⟩,
    fun ψ hψ ↦ hom_ext fun x ↦ (hψ.2 x).trans (lift_ι f x).symm⟩

end FreeTopGroup

namespace FreeAbelianTopGroup

/-- The letters generate the free abelian group algebraically. -/
theorem closure_range_ι : Subgroup.closure (range (ι : X → FreeAbelianTopGroup X)) = ⊤ := by
  let S := Subgroup.closure (range (ι : X → FreeAbelianTopGroup X))
  let f : X → S := fun x ↦ ⟨ι x, Subgroup.subset_closure (mem_range_self x)⟩
  have he : S.subtype.comp (lift f) = MonoidHom.id _ := by
    apply hom_ext
    intro x
    rw [MonoidHom.comp_apply, lift_ι]
    rfl
  apply top_unique
  intro w _
  have hw : S.subtype (lift f w) = w := DFunLike.congr_fun he w
  exact hw ▸ (show S.subtype (lift f w) ∈ S from (lift f w).property)

instance [TopologicalSpace X] [CompactSpace X] : SigmaCompactSpace (FreeAbelianTopGroup X) :=
  sigmaCompactSpace_of_compact_generators closure_range_ι continuous_ι

variable [TopologicalSpace X] [T35Space X]

/-- The free abelian topological group on a Tychonoff space is Hausdorff. -/
instance (priority := low) instT2SpaceOfT35Space : T2Space (FreeAbelianTopGroup X) := by
  let : CommGroup (Step (FreeAbelianTopGroup ℕ)) :=
    { (inferInstance : Group (Step (FreeAbelianTopGroup ℕ))) with
      mul_comm := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ mul_comm _ _ }
  refine t2Space_of_step_lifts closure_range_ι (ι : ℕ → FreeAbelianTopGroup ℕ) ?_ ?_
  · exact fun f ↦ ⟨lift f, lift_ι f⟩
  exact fun f hf ↦ ⟨lift f, continuous_lift hf, lift_ι f⟩

/-- The generator map into the free abelian topological group is a closed embedding. -/
theorem isClosedEmbedding_ι : IsClosedEmbedding (ι : X → FreeAbelianTopGroup X) := by
  apply isClosedEmbedding_of_real_lifts closure_range_ι continuous_ι ι_injective
  intro f hf
  refine ⟨lift (ofAdd ∘ f), continuous_lift (continuous_ofAdd.comp hf), fun x ↦ ?_⟩
  rw [lift_ι]
  rfl

/-- Markov's free abelian topological group on a Tychonoff space contains a closed copy
of its generators and satisfies the universal property for all abelian topological groups. -/
theorem markov :
    IsTopologicalGroup (FreeAbelianTopGroup X) ∧ T2Space (FreeAbelianTopGroup X) ∧
      IsClosedEmbedding (ι : X → FreeAbelianTopGroup X) ∧
      ∀ (H : Type v) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H],
        ∀ f : X → H, Continuous f →
          ∃! φ : FreeAbelianTopGroup X →* H, Continuous φ ∧ ∀ x, φ (ι x) = f x := by
  refine ⟨inferInstance, inferInstance, isClosedEmbedding_ι, fun H _ _ _ f hf ↦ ?_⟩
  exact ⟨lift f, ⟨continuous_lift hf, lift_ι f⟩,
    fun ψ hψ ↦ hom_ext fun x ↦ (hψ.2 x).trans (lift_ι f x).symm⟩

end FreeAbelianTopGroup

end TopologyByExample
