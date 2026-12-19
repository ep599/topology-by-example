/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
import TopologyByExample.Theorems.CompactAbelian.PeterWeyl
public import TopologyByExample.Theorems.CompactAbelian.SeparableQuotientOnto

/-!
# Pontryagin duality for compact abelian groups

Embed the group by evaluation in a product of circles. Every point outside the image is
separated from it by a continuous character of the quotient. Such a character pulls back to a
finite monomial, so the point violates a relation in the dual group. This proves surjectivity
onto the entire group of characters of the discrete dual.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

open TopologyByExample.OpenProblems.Solutions.CompactAbelian

namespace TopologyByExample.CompactAbelian

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [CompactSpace A]

/-- Every abstract character of the dual of a compact abelian group is evaluation. -/
theorem exists_evaluation (p : ContinuousMonoidHom A Circle →* Circle) :
    ∃ a : A, ∀ χ, p χ = χ a := by
  let D := ContinuousMonoidHom A Circle
  let e := piHom (fun χ : D ↦ χ)
  let S := (e : A →* (D → Circle)).range
  have : IsClosed (S : Set (D → Circle)) := by
    change IsClosed (Set.range e)
    exact (isCompact_range e.continuous).isClosed
  suffices h : (fun χ ↦ p χ) ∈ S by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun χ ↦ (congrFun ha χ).symm⟩
  by_contra h
  let q : ContinuousMonoidHom (D → Circle) ((D → Circle) ⧸ S) :=
    ⟨QuotientGroup.mk' S, continuous_quot_mk⟩
  have hq : q (fun χ ↦ p χ) ≠ 1 := mt (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨ψ, hψ⟩ := charsSeparate_of_compact _ _ hq
  obtain ⟨F, n, hF⟩ :=
    exists_finset_zpow_char_pi (ContinuousMonoidHom.id Circle) exists_zpow_of_circle_char (ψ.comp q)
  have hrel : ∏ χ ∈ F, χ ^ n χ = (1 : D) := by
    refine ContinuousMonoidHom.ext fun a ↦ ?_
    change evalHom a (∏ χ ∈ F, χ ^ n χ) = 1
    rw [map_prod]
    simp only [map_zpow, evalHom_apply]
    change ∏ χ ∈ F, ContinuousMonoidHom.id Circle (e a χ) ^ n χ = 1
    rw [← hF, ContinuousMonoidHom.comp_toFun]
    have he : q (e a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [he, map_one]
  apply hψ
  change (ψ.comp q) (fun χ ↦ p χ) = 1
  rw [hF]
  change ∏ χ ∈ F, p χ ^ n χ = 1
  simpa only [map_prod, map_zpow, map_one] using congrArg p hrel

/-- The evaluation homomorphism into the Pontryagin bidual. -/
def evaluation (A : Type*) [CommGroup A] [TopologicalSpace A] [CompactSpace A] :
    A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a := (⟨evalHom a, continuous_eval_const a⟩ :
    ContinuousMonoidHom (ContinuousMonoidHom A Circle) Circle)
  map_one' := PontryaginDual.ext fun χ ↦ map_one χ
  map_mul' x y := PontryaginDual.ext fun χ ↦ map_mul χ x y
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    exact continuous_eval.comp continuous_swap

/-- Evaluation acts on each continuous character by applying it to the given point. -/
@[simp]
theorem evaluation_apply (a : A) (χ : PontryaginDual A) : evaluation A a χ = χ a := rfl

variable [IsTopologicalGroup A] [T2Space A]

/-- The natural map to the bidual is bijective on compact Hausdorff abelian groups. -/
theorem evaluation_bijective : Function.Bijective (evaluation A) := by
  constructor
  · intro a b h
    by_contra hne
    obtain ⟨χ, hχ⟩ := charsSeparate_of_compact A _ (div_ne_one.mpr hne)
    apply hχ
    rw [map_div, div_eq_one]
    exact DFunLike.congr_fun h χ
  · intro p
    obtain ⟨a, ha⟩ := exists_evaluation
      (p : ContinuousMonoidHom (ContinuousMonoidHom A Circle) Circle).toMonoidHom
    exact ⟨a, PontryaginDual.ext fun χ ↦ (ha χ).symm⟩

/-- Pontryagin duality for compact Hausdorff abelian groups. -/
def bidualEquiv : A ≃ₜ* PontryaginDual (PontryaginDual A) :=
  .mk' (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (evaluation A) evaluation_bijective) (evaluation A).continuous)
    (map_mul (evaluation A))

/-- The bidual equivalence is evaluation. -/
@[simp]
theorem bidualEquiv_apply (a : A) (χ : PontryaginDual A) : bidualEquiv a χ = χ a := rfl

end TopologyByExample.CompactAbelian
