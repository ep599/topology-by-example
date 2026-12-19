/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CwManifoldConvex
import all TopologyByExample.Theorems.EuclideanCharts
import all TopologyByExample.Theorems.CwManifoldCycles
import all TopologyByExample.Theorems.CwManifoldConvex

/-!
# Local classes when top homology vanishes

Work in degree one below the dimension. Among classes on the complement of a compactum
we retain those mapping to zero on the whole space. Mayer–Vietoris identifies these
classes in a chart with the homology of the punctured chart if top homology vanishes.
The kernel condition ensures agreement even over empty overlaps.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.LocalModels.Fundamental

noncomputable section

universe u

variable {X : Type u} [TopologicalSpace X] {A B D : Set X} {n : ℕ}

/-- Classes on the complement of a subset which vanish in the ambient space. -/
public abbrev localKernel (F : Type) [Field F] (A : Set X) (n : ℕ) :=
  LinearMap.ker (singularHomologyMap F
    (⟨Set.inclusion (subset_univ Aᶜ), continuous_inclusion _⟩ : C((Aᶜ : Set X),
      (univ : Set X))) n).hom

variable {F : Type} [Field F]

private def restrict (h : A ⊆ B) (n : ℕ) : localKernel F B n →ₗ[F] localKernel F A n :=
  (res h n).restrict fun x hx ↦ by
    change push (subset_univ _) n (push _ n x) = 0
    rw [push_push]
    exact hx

private theorem restrict_restrict (h : A ⊆ B) (k : B ⊆ D) (z : localKernel F D n) :
    restrict h n (restrict k n z) = restrict (h.trans k) n z :=
  Subtype.ext (res_res h k z.val)

private theorem patch [T2Space X] (ha : IsCompact A) (hb : IsCompact B)
    (x : localKernel F A n) (y : localKernel F B n)
    (he : restrict inter_subset_left n x = restrict inter_subset_right n y) :
    ∃ z : localKernel F (A ∪ B) n,
      restrict subset_union_left n z = x ∧ restrict subset_union_right n z = y := by
  obtain ⟨z, hx, hy⟩ := join ha hb x.val y.val (congrArg Subtype.val he)
  have hz : push (subset_univ _) n z = 0 := by
    have h : push (subset_univ _) n x.val = 0 := x.property
    rw [← hx] at h
    exact (push_push _ _ _).symm.trans h
  exact ⟨⟨z, hz⟩, Subtype.ext hx, Subtype.ext hy⟩

private def intoComplement (F : Type) [Field F]
    (A : Set X) (B : Set X) [ContractibleSpace B] (hn : 1 ≤ n) :
    H F (B ∩ Aᶜ) n →ₗ[F] localKernel F A n :=
  (push inter_subset_right n).codRestrict _ fun x ↦ by
    change push (subset_univ _) n (push _ n x) = 0
    rw [push_push, ← push_push (inter_subset_left : B ∩ Aᶜ ⊆ B) (subset_univ B)]
    have : Subsingleton (H F B n) := contractible_singularHomology_subsingleton F hn
    rw [Subsingleton.elim (push inter_subset_left n x) 0, map_zero]

private theorem intoComplement_bijective [T2Space X] [ContractibleSpace B]
    [Subsingleton (SingularHomology F X (n + 1))] (ha : IsCompact A) (hb : IsOpen B)
    (h : A ⊆ B) (hn : 1 ≤ n) : Function.Bijective (intoComplement F A B hn) := by
  have hc : B ∪ Aᶜ = univ := by grind
  have hv : Subsingleton (H F (B ∪ Aᶜ) (n + 1)) := by
    rw [hc]
    exact (Homeomorph.singularHomologyEquiv F (Homeomorph.Set.univ X)
      (n + 1)).toEquiv.subsingleton
  have : Subsingleton (H F B n) := contractible_singularHomology_subsingleton F hn
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    exact detect hb ha.isClosed.isOpen_compl hv _ (Subsingleton.elim _ _)
      (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val he)
  · intro y
    have aux (C : Set X) (he : C = univ) (hs : Aᶜ ⊆ C) : push hs n y.val = 0 := by
      subst C
      exact y.property
    obtain ⟨x, -, hx⟩ := glue hb ha.isClosed.isOpen_compl (0 : H F B n) y.val
      ((map_zero _).trans (aux _ hc subset_union_right).symm)
    exact ⟨x, Subtype.ext hx⟩

variable {f : E.{u} n → X} {K L : Set (E.{u} n)}

private def inside (hf : IsOpenEmbedding f) (K : Set (E.{u} n)) :
    (Kᶜ : Set (E.{u} n)) ≃ₜ (range f ∩ (f '' K)ᶜ : Set X) := by
  have he : f '' Kᶜ = range f ∩ (f '' K)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self _, fun h ↦ hx ((hf.injective.mem_set_image).mp h)⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, fun h ↦ hx (mem_image_of_mem _ h), rfl⟩
  exact (hf.isEmbedding.homeomorphImage Kᶜ).trans (Homeomorph.setCongr he)
variable [T2Space X] [Subsingleton (SingularHomology F X (n + 1))]

private def chartEquiv (hf : IsOpenEmbedding f) (hk : IsCompact K) (hn : 1 ≤ n) :
    G F K n ≃ₗ[F] localKernel F (f '' K) n := by
  have : ContractibleSpace (range f) := hf.isEmbedding.toHomeomorph.symm.contractibleSpace
  exact (homotopyEquivSingularHomologyEquiv F (inside hf K).toHomotopyEquiv n).trans
    (LinearEquiv.ofBijective _ (intoComplement_bijective (hk.image hf.continuous)
      hf.isOpen_range (image_subset_range f K) hn))

private def localMap (hf : IsOpenEmbedding f) (K : Set (E.{u} n)) :
    C((Kᶜ : Set (E.{u} n)), ((f '' K)ᶜ : Set X)) :=
  (incl inter_subset_right).comp (inside hf K).toContinuousMap

private theorem chart_val (hf : IsOpenEmbedding f) (hk : IsCompact K) (hn : 1 ≤ n)
    (z : G F K n) :
    (chartEquiv hf hk hn z).val = singularHomologyMap F (localMap hf K) n z :=
  congrArg (fun g ↦ g.hom z) (singularHomologyMap_comp F (incl inter_subset_right)
    (inside hf K).toContinuousMap n).symm

private theorem chart_restrict (hf : IsOpenEmbedding f) (hk : IsCompact K) (hl : IsCompact L)
    (hn : 1 ≤ n) (h : L ⊆ K) (z : G F K n) :
    restrict (image_mono (f := f) h) n (chartEquiv hf hk hn z) =
      chartEquiv hf hl hn (res h n z) := by
  have eq : (incl (compl_subset_compl.mpr (image_mono h))).comp (localMap hf K) =
      (localMap hf L).comp (incl (compl_subset_compl.mpr h)) :=
    ContinuousMap.ext fun _ ↦ Subtype.ext rfl
  have he := congrArg (fun g ↦ singularHomologyMap F g n) eq
  rw [singularHomologyMap_comp, singularHomologyMap_comp] at he
  apply Subtype.ext
  change res _ n (chartEquiv hf hk hn z).val = _
  rw [chart_val, chart_val]
  exact congrArg (fun g ↦ g.hom z) he

private def PointDetected (F : Type) [Field F] (A : Set X) (n : ℕ) : Prop :=
  ∀ z : localKernel F A n, (∀ x ∈ A, ∀ h : {x} ⊆ A, restrict h n z = 0) → z = 0

private theorem chart_detect (hf : IsOpenEmbedding f) (hk : IsCompact K) (hn : 1 ≤ n) :
    PointDetected F (f '' K) n := by
  intro z hz
  obtain ⟨w, rfl⟩ := (chartEquiv hf hk hn).surjective z
  suffices w = 0 by rw [this, map_zero]
  apply euclidean_detection hn hk
  intro p hp h
  have zero : restrict (image_mono (f := f) h) n (chartEquiv hf hk hn w) = 0 := by
    have hh (C : Set X) (he : C = {f p}) (k : C ⊆ f '' K) :
        restrict k n (chartEquiv hf hk hn w) = 0 := by
      subst C
      exact hz _ (mem_image_of_mem _ hp) k
    exact hh _ (show f '' {p} = {f p} from image_singleton) _
  rw [chart_restrict hf hk isCompact_singleton hn h] at zero
  exact (map_eq_zero_iff _ (chartEquiv hf isCompact_singleton hn).injective).mp zero

private theorem compact_detect (hf : IsOpenEmbedding f) (ha : IsCompact A) (hs : A ⊆ range f)
    (hn : 1 ≤ n) : PointDetected F A n := by
  have he : f '' (f ⁻¹' A) = A := image_preimage_eq_of_subset hs
  have hk := hf.isEmbedding.isCompact_iff.mpr (he.symm ▸ ha : IsCompact (f '' (f ⁻¹' A)))
  exact he ▸ chart_detect hf hk hn

private theorem compact_convex_point (hf : IsOpenEmbedding f)
    (hk : IsCompact K) (hc : Convex ℝ K) (hn : 1 ≤ n)
    (x : X) (hx : x ∈ f '' K) (h : {x} ⊆ f '' K) :
    Function.Bijective (restrict (F := F) h n) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have aux (A : Set X) (he : A = f '' {p}) (h : A ⊆ f '' K) :
      Function.Bijective (restrict (F := F) h n) := by
    subst A
    let e := chartEquiv (F := F) hf hk hn
    let a := singleton_subset_iff.mpr hp
    apply (Function.Bijective.of_comp_iff _ e.bijective).mp
    have heq : (restrict h n) ∘ e =
        (chartEquiv (F := F) hf isCompact_singleton hn) ∘ (res a n) :=
      funext (chart_restrict hf hk isCompact_singleton hn a)
    rw [heq]
    exact (chartEquiv hf isCompact_singleton hn).bijective.comp (convexPoint F hk hc hp a)
  exact aux _ (show f '' {p} = {f p} from image_singleton).symm h

private structure Piece (F : Type) [Field F] (A : Set X) (n : ℕ) : Prop where
  compact : IsCompact A
  line : Nonempty (localKernel F A n ≃ₗ[F] F)
  point : ∀ p ∈ A, ∀ h : {p} ⊆ A, Function.Bijective (restrict (F := F) h n)
  detect : ∀ B, IsCompact B → B ⊆ A → PointDetected F B n

open Metric

private theorem small (hn : 1 ≤ n) {x : X} (hx : At x (Fin (n + 1) → ℝ))
    (V : Set X) (hv : V ∈ 𝓝 x) : ∃ A, Piece F A n ∧ x ∈ interior A ∧ A ⊆ V := by
  obtain ⟨e, he⟩ := hx.change Homeomorph.ulift.{u, 0}.symm
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  let b := OpenPartialHomeomorph.univBall (e x) r
  let g := b.trans e.symm
  have hg : g.source = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have hz : z ∈ b.source := by simp only [OpenPartialHomeomorph.univBall_source, mem_univ, b]
    refine ⟨hz, hs ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source hz
  have hf := g.isOpenEmbedding hg
  have hx : g 0 = x := by
    change e.symm (b 0) = x
    rw [show b 0 = e x from OpenPartialHomeomorph.univBall_apply_zero _ _, e.left_inv he]
  obtain ⟨t, ht, htv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.continuous.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (g 0) by rw [hx]; exact hv))
  have hk := isCompact_closedBall (0 : E.{u} n) t
  have hc := convex_closedBall (0 : E.{u} n) t
  refine ⟨g '' closedBall 0 t, ⟨hk.image hf.continuous, ?_,
    compact_convex_point hf hk hc hn, fun _ hB hS ↦
      compact_detect hf hB (hS.trans (image_subset_range g _)) hn⟩, ?_, image_subset_iff.mpr htv⟩
  · exact ⟨(chartEquiv hf hk hn).symm.trans
      ((radialEquiv F hk hc (mem_closedBall_self ht.le) n).trans
        (singularHomologyEuclSphereTopEquiv F n hn))⟩
  · rw [← hx]
    exact interior_maximal (image_mono ball_subset_closedBall) (hf.isOpenMap _ isOpen_ball)
      (mem_image_of_mem g (mem_ball_self ht))

end
end TopologyByExample.LocalModels.Fundamental
