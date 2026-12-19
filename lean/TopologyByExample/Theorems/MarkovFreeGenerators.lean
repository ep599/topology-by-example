/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.MarkovFreeSeparation
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Closed embeddings of generators and bounded word lengths

Real-valued tests recover the original topology of the generator space. If the
ambient group is Tychonoff, the generators also form a closed subset. At a point
of their closure every continuous real function agrees with the homomorphism
extending its restriction to the generators, so that point cannot lie outside
a finite set of generators supporting it.

In a topological group, words of bounded length in a compact set form a compact set.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver.
-/

open Set Topology Multiplicative
open scoped Pointwise

namespace TopologyByExample.MarkovFree

variable {X G : Type*} [Group G]

section RealTests

variable [TopologicalSpace X] [TopologicalSpace G] {ι : X → G}

/-- The generators of a Tychonoff group form a closed set if all continuous real
functions on the generator space have continuous homomorphic extensions. -/
public theorem isClosed_range_of_real_lifts [T35Space G]
    (hgen : Subgroup.closure (range ι) = ⊤) (hi : Continuous ι)
    (hl : ∀ f : X → ℝ, Continuous f → ∃ φ : G →* Multiplicative ℝ,
      Continuous φ ∧ ∀ x, (φ (ι x)).toAdd = f x) :
    IsClosed (range ι) := by
  apply isClosed_of_closure_subset
  intro w hw
  by_contra h
  obtain ⟨s, hs, hws⟩ := exists_finite_letters hgen w
  obtain ⟨u, hu, huw, hus⟩ := CompletelyRegularSpace.completely_regular w (ι '' s)
    (hs.image ι).isClosed (fun h' ↦ h (image_subset_range _ _ h'))
  let f (g : G) := 1 - (u g : ℝ)
  have hf : Continuous f := continuous_const.sub (continuous_subtypeVal.comp hu)
  obtain ⟨φ, hφ, he⟩ := hl (f ∘ ι) (hf.comp hi)
  have hzero : EqOn φ (1 : G →* Multiplicative ℝ) (ι '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    apply toAdd.injective
    rw [he]
    change 1 - (u (ι x) : ℝ) = 0
    rw [hus (mem_image_of_mem _ hx)]
    exact sub_self 1
  have hagree : EqOn (toAdd ∘ φ) f (range ι) := by
    rintro _ ⟨x, rfl⟩
    exact he x
  have eq := hagree.closure (continuous_toAdd.comp hφ) hf hw
  have h1 : φ w = 1 := MonoidHom.eqOn_closure hzero hws
  change (φ w).toAdd = 1 - (u w : ℝ) at eq
  rw [h1, huw] at eq
  exact zero_ne_one ((show (0 : ℝ) = 1 - 0 from eq).trans (sub_zero _))

omit [Group G] in
/-- A continuous injection from a completely regular space is an embedding if all
continuous real functions extend along it. -/
public theorem isEmbedding_of_real_extensions [CompletelyRegularSpace X]
    (hi : Continuous ι) (hinj : Function.Injective ι)
    (hl : ∀ f : X → ℝ, Continuous f → ∃ g : G → ℝ, Continuous g ∧ g ∘ ι = f) :
    IsEmbedding ι := by
  refine ⟨⟨TopologicalSpace.ext_isClosed fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩, hinj⟩
  · refine isClosed_induced_iff'.mpr fun x hx ↦ ?_
    by_contra h
    obtain ⟨u, hu, hux, hus⟩ := CompletelyRegularSpace.completely_regular x s hs h
    obtain ⟨g, hg, he⟩ := hl (fun y ↦ (u y : ℝ)) (continuous_subtypeVal.comp hu)
    have he' (y) : g (ι y) = (u y : ℝ) := congrFun he y
    have h1 : ι '' s ⊆ g ⁻¹' {1} := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_preimage, he', hus hy]
      rfl
    have hv : g (ι x) = 1 := closure_minimal h1 (isClosed_singleton.preimage hg) hx
    rw [he', hux] at hv
    exact zero_ne_one hv
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp hs
  exact ht.preimage hi

/-- A generating injection into a Hausdorff topological group is a closed embedding
if the domain is completely regular and all continuous real functions lift. -/
public theorem isClosedEmbedding_of_real_lifts [CompletelyRegularSpace X]
    [IsTopologicalGroup G] [T2Space G]
    (hgen : Subgroup.closure (range ι) = ⊤) (hi : Continuous ι) (hinj : Function.Injective ι)
    (hl : ∀ f : X → ℝ, Continuous f → ∃ φ : G →* Multiplicative ℝ,
      Continuous φ ∧ ∀ x, (φ (ι x)).toAdd = f x) :
    IsClosedEmbedding ι := by
  let := IsTopologicalGroup.rightUniformSpace G
  have : T35Space G := {}
  refine ⟨isEmbedding_of_real_extensions hi hinj ?_, isClosed_range_of_real_lifts hgen hi hl⟩
  intro f hf
  obtain ⟨φ, hc, he⟩ := hl f hf
  exact ⟨toAdd ∘ φ, continuous_toAdd.comp hc, funext he⟩

end RealTests

/-- Products of at most n generators and their inverses, padded with identities. -/
public def wordStage (ι : X → G) (n : ℕ) : Set G :=
  (insert 1 (range ι ∪ (range ι)⁻¹)) ^ n

/-- The bounded word stages are increasing. -/
public theorem monotone_wordStage (ι : X → G) : Monotone (wordStage ι) :=
  fun _ _ h ↦ pow_subset_pow_right (mem_insert _ _) h

/-- The bounded word stages exhaust a group generated by the given letters. -/
public theorem iUnion_wordStage {ι : X → G} (hgen : Subgroup.closure (range ι) = ⊤) :
    ⋃ n, wordStage ι n = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ Subgroup.closure (range ι) := by rw [hgen]; trivial
  induction hx using Subgroup.closure_induction_right with
  | one => exact mem_iUnion.mpr ⟨0, by simp [wordStage]⟩
  | mul_right a _ b hb ih =>
    obtain ⟨n, hn⟩ := mem_iUnion.mp ih
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [wordStage, pow_succ]
    exact mul_mem_mul hn (Or.inr (Or.inl hb))
  | mul_inv_cancel a _ b hb ih =>
    obtain ⟨n, hn⟩ := mem_iUnion.mp ih
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [wordStage, pow_succ]
    exact mul_mem_mul hn (Or.inr (Or.inr (by simpa using hb)))

/-- Bounded word length in a compact set of letters defines a compact subset. -/
public theorem isCompact_wordStage [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace G] [IsTopologicalGroup G] {ι : X → G} (hi : Continuous ι) (n : ℕ) :
    IsCompact (wordStage ι n) := by
  unfold wordStage
  induction n with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ n ih =>
    rw [pow_succ]
    have hc := isCompact_range hi
    exact ih.mul ((hc.union hc.inv).insert 1)

/-- A topological group generated by a compact set is σ-compact. -/
public theorem sigmaCompactSpace_of_compact_generators [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace G] [IsTopologicalGroup G] {ι : X → G}
    (hgen : Subgroup.closure (range ι) = ⊤) (hi : Continuous ι) : SigmaCompactSpace G :=
  ⟨wordStage ι, isCompact_wordStage hi, iUnion_wordStage hgen⟩

/-- A Hausdorff group generated by a continuous image of a compact space is exhausted by
an increasing sequence of compact closed word stages. -/
public theorem compact_wordStages [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ι : X → G}
    (hgen : Subgroup.closure (range ι) = ⊤) (hi : Continuous ι) :
    Monotone (wordStage ι) ∧ (⋃ n, wordStage ι n = univ) ∧
      ∀ n, IsCompact (wordStage ι n) ∧ IsClosed (wordStage ι n) :=
  ⟨monotone_wordStage ι, iUnion_wordStage hgen,
    fun n ↦ ⟨isCompact_wordStage hi n, (isCompact_wordStage hi n).isClosed⟩⟩

end TopologyByExample.MarkovFree
