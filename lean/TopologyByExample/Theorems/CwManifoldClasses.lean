/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CwManifoldKernel
public import TopologyByExample.Theorems.EuclideanCharts
import all TopologyByExample.Theorems.CwManifoldCycles
import all TopologyByExample.Theorems.CwManifoldKernel

/-!
# Top homology and compatible local classes

If top homology vanished, compatible nonzero classes in the kernels for complements of
points would glue to a nonzero class on the empty set. Over the field of two elements
compatibility is automatic.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.LocalModels.Fundamental

noncomputable section

variable {F : Type} [Field F] {X : Type*} [TopologicalSpace X] {A B : Set X} {n : ℕ}

private def Extends (v : ∀ x : X, localKernel F {x} n) (A : Set X) : Prop :=
  ∃ z : localKernel F A n, ∀ p : X, p ∈ A →
    ∀ h : ({p} : Set X) ⊆ A, restrict (F := F) h n z = v p

variable [T2Space X]

private theorem Extends.union {v : ∀ x : X, localKernel F {x} n}
    (ha : IsCompact A) (hb : IsCompact B) (hd : PointDetected F (A ∩ B) n)
    (sa : Extends v A) (sb : Extends v B) : Extends v (A ∪ B) := by
  obtain ⟨x, hx⟩ := sa
  obtain ⟨y, hy⟩ := sb
  have he : restrict (inter_subset_left : A ∩ B ⊆ A) n x = restrict inter_subset_right n y := by
    apply sub_eq_zero.mp
    apply hd
    intro p hp h
    rw [map_sub, restrict_restrict, restrict_restrict]
    exact sub_eq_zero.mpr ((hx p hp.1 (singleton_subset_iff.mpr hp.1)).trans
      (hy p hp.2 (singleton_subset_iff.mpr hp.2)).symm)
  obtain ⟨z, hz, hz'⟩ := patch ha hb x y he
  refine ⟨z, fun p hp _ ↦ ?_⟩
  rcases hp with hp | hp
  · subst x
    have := hx p hp (singleton_subset_iff.mpr hp)
    rwa [restrict_restrict] at this
  · subst y
    have := hy p hp (singleton_subset_iff.mpr hp)
    rwa [restrict_restrict] at this

private theorem impossible [CompactSpace X] [Nonempty X]
    (v : ∀ x : X, localKernel F {x} n) (hv : ∀ x, v x ≠ 0)
    (h : ∀ x : X, ∃ A, Piece F A n ∧ x ∈ interior A ∧ Extends v A) : False := by
  let P (A : Set X) := Piece F A n ∧ Extends v A
  obtain ⟨L, hL, he⟩ := cover_hull (P := P) (isCompact_univ (X := X)) fun x _ ↦ by
    obtain ⟨A, ha, hx, hs⟩ := h x
    exact ⟨A, ⟨ha, hs⟩, hx⟩
  have hall (K : Set X) (hk : Hull P K) : Extends v K := by
    induction hk with
    | empty => exact ⟨0, fun _ hp ↦ (notMem_empty _ hp).elim⟩
    | @union A B ha hb ih =>
      have hc := ha.compact (fun _ hh ↦ hh.1.compact)
      exact ih.union hc hb.1.compact
        (hb.1.detect _ (hc.inter hb.1.compact) inter_subset_right) hb.2
  obtain ⟨z, hz⟩ := hall L hL
  have : IsEmpty (Lᶜ : Set X) := ⟨fun y ↦ y.property (he (mem_univ _))⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have hp := he (mem_univ p)
  have hzero : z = 0 := Subtype.ext ((isEmpty_singularHomology_subsingleton F
    (X := (Lᶜ : Set X)) n).elim _ _)
  exact hv p ((hz p hp (singleton_subset_iff.mpr hp)).symm.trans
    (by rw [hzero, map_zero]))

omit [T2Space X] in
private theorem Piece.point_line (ha : Piece F A n) {x : X} (hx : x ∈ A) :
    Nonempty (localKernel F {x} n ≃ₗ[F] F) := by
  obtain ⟨e⟩ := ha.line
  exact ⟨(LinearEquiv.ofBijective _
    (ha.point x hx (singleton_subset_iff.mpr hx))).symm.trans e⟩

private abbrev Two := ZMod 2

/-- For a nonempty compact Hausdorff manifold without boundary of dimension at least
two, the top homology with coefficients in the field of two elements is nonzero. -/
public theorem modTwo_top [CompactSpace X] [Nonempty X] (hn : 1 ≤ n)
    (h : ∀ x : X, At x (Fin (n + 1) → ℝ)) :
    Nontrivial (SingularHomology (ZMod 2) X (n + 1)) := by
  by_contra! hzero
  have line (x : X) : Nonempty (localKernel Two {x} n ≃ₗ[Two] Two) := by
    obtain ⟨A, ha, hx, -⟩ := small (F := Two) hn (h x) univ Filter.univ_mem
    exact ha.point_line (interior_subset hx)
  let e := fun x ↦ (line x).some
  let v := fun x ↦ (e x).symm 1
  refine impossible v (fun x ↦ (map_ne_zero_iff _ (e x).symm.injective).mpr one_ne_zero)
    (fun x ↦ ?_)
  obtain ⟨A, ha, hx, -⟩ := small (F := Two) hn (h x) univ Filter.univ_mem
  obtain ⟨u⟩ := ha.line
  refine ⟨A, ha, hx, u.symm 1, fun p hp a ↦ ?_⟩
  have eq : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  apply (e p).injective
  rw [show v p = (e p).symm 1 from rfl, LinearEquiv.apply_symm_apply]
  exact eq _ ((map_ne_zero_iff _ (e p).injective).mpr
    ((map_ne_zero_iff _ (ha.point p hp a).injective).mpr
      ((map_ne_zero_iff _ u.symm.injective).mpr one_ne_zero)))

end

end TopologyByExample.LocalModels.Fundamental
