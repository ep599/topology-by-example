/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.SingularHomologyMayerVietoris
import all TopologyByExample.Theorems.SingularHomologyMayerVietoris
import Mathlib.Tactic.Lemma

/-!
# Homology classes on complements of compact sets

We express Mayer–Vietoris in terms of restrictions to smaller compacta. A class on the
complement of a compact set extends to the complement of some neighbourhood, since it has
a representative cycle with compact support.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.LocalModels.Fundamental

noncomputable section

universe u

variable {F : Type} [Field F]

variable {X : Type u} [TopologicalSpace X] {A B C : Set X} {n : ℕ}

private abbrev H (F : Type) [Field F] (A : Set X) (n : ℕ) := SingularHomology F A n

private def incl (h : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

private def push (h : A ⊆ B) (n : ℕ) : H F A n →ₗ[F] H F B n :=
  (singularHomologyMap F (incl h) n).hom

private theorem push_push (h : A ⊆ B) (k : B ⊆ C) (z : H F A n) :
    push k n (push h n z) = push (h.trans k) n z := by
  exact congrArg (fun f ↦ f.hom z) (singularHomologyMap_comp F (incl k) (incl h) n).symm

private abbrev pre (A B : Set X) : Set B := Subtype.val ⁻¹' A

private def homeo (h : A ⊆ B) : A ≃ₜ (pre A B) where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_inclusion h).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private def lift (h : A ⊆ B) (n : ℕ) : H F A n ≃ₗ[F] H F (pre A B) n :=
  homotopyEquivSingularHomologyEquiv F (homeo h).toHomotopyEquiv n

private theorem lower (h : A ⊆ B) (z : H F A n) :
    singularHomologyMap F (mvInclUToX (pre A B)) n (lift h n z) = push h n z := by
  exact congrArg (fun f ↦ f.hom z) (singularHomologyMap_comp F (mvInclUToX (pre A B))
    (homeo h).toContinuousMap n).symm

private def both (h : A ∩ B ⊆ C) : (A ∩ B : Set X) ≃ₜ (pre A C ∩ pre B C : Set C) :=
  homeo h

private theorem left (h : A ⊆ C) (B : Set X) (z : H F (A ∩ B) n) :
    singularHomologyMap F (mvInclUVToU (pre A C) (pre B C)) n
      (lift (inter_subset_left.trans h : A ∩ B ⊆ C) n z) =
        lift h n (push inter_subset_left n z) := by
  have eq : (mvInclUVToU (pre A C) (pre B C)).comp
      (both (inter_subset_left.trans h)).toContinuousMap =
      (homeo h).toContinuousMap.comp (incl (inter_subset_left : A ∩ B ⊆ A)) := rfl
  have hh := congrArg (fun f ↦ singularHomologyMap F f n) eq
  rw [singularHomologyMap_comp, singularHomologyMap_comp] at hh
  exact congrArg (fun f ↦ f.hom z) hh

private theorem right (A : Set X) (h : B ⊆ C) (z : H F (A ∩ B) n) :
    singularHomologyMap F (mvInclUVToV (pre A C) (pre B C)) n
      (lift (inter_subset_right.trans h : A ∩ B ⊆ C) n z) =
        lift h n (push inter_subset_right n z) := by
  have eq : (mvInclUVToV (pre A C) (pre B C)).comp
      (both (inter_subset_right.trans h)).toContinuousMap =
      (homeo h).toContinuousMap.comp (incl (inter_subset_right : A ∩ B ⊆ B)) := rfl
  have hh := congrArg (fun f ↦ singularHomologyMap F f n) eq
  rw [singularHomologyMap_comp, singularHomologyMap_comp] at hh
  exact congrArg (fun f ↦ f.hom z) hh

-- Express the two exactness statements for arbitrary open subsets of the ambient space.
private theorem detect (ha : IsOpen A) (hb : IsOpen B)
    (hs : Subsingleton (H F (A ∪ B) (n + 1))) (z : H F (A ∩ B) n)
    (h₁ : push inter_subset_left n z = 0) (h₂ : push inter_subset_right n z = 0) : z = 0 := by
  let U := pre A (A ∪ B)
  let V := pre B (A ∪ B)
  have hc : U ∪ V = univ := eq_univ_of_forall fun x ↦ x.property
  let l := lift (F := F) (inter_subset_left.trans subset_union_left : A ∩ B ⊆ A ∪ B) n
  have hm : mayerVietorisIn F U V n (l z) = 0 := by
    exact Prod.ext ((left (subset_union_left : A ⊆ A ∪ B) B z).trans (by rw [h₁, map_zero]; rfl))
      (by simpa [h₂] using congrArg Neg.neg (right A (subset_union_right : B ⊆ A ∪ B) z))
  obtain ⟨w, hw⟩ := (mayerVietoris_exact_left F (ha.preimage continuous_subtypeVal)
    (hb.preimage continuous_subtypeVal) hc n _).mp hm
  rw [hs.elim w 0, map_zero] at hw
  exact l.injective (hw.symm.trans (map_zero l).symm)

private theorem glue (ha : IsOpen A) (hb : IsOpen B) (x : H F A n) (y : H F B n)
    (he : push subset_union_left n x = push subset_union_right n y) :
    ∃ z : H F (A ∩ B) n, push inter_subset_left n z = x ∧ push inter_subset_right n z = y := by
  let U := pre A (A ∪ B)
  let V := pre B (A ∪ B)
  have hc : U ∪ V = univ := eq_univ_of_forall fun x ↦ x.property
  let l := lift (F := F) (inter_subset_left.trans subset_union_left : A ∩ B ⊆ A ∪ B) n
  let a := lift (F := F) (subset_union_left : A ⊆ A ∪ B) n
  let b := lift (F := F) (subset_union_right : B ⊆ A ∪ B) n
  have hm : mayerVietorisOut F U V n (a x, -b y) = 0 := by
    rw [mayerVietorisOut_apply, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact (lower subset_union_left x).trans (he.trans (lower subset_union_right y).symm)
  obtain ⟨w, hw⟩ := (mayerVietoris_exact_mid F (ha.preimage continuous_subtypeVal)
    (hb.preimage continuous_subtypeVal) hc n _).mp hm
  obtain ⟨z, rfl⟩ := l.surjective w
  exact ⟨z,
    a.injective ((left (subset_union_left : A ⊆ A ∪ B) B z).symm.trans (congrArg Prod.fst hw)),
    b.injective ((right A (subset_union_right : B ⊆ A ∪ B) z).symm.trans
      (neg_injective (congrArg Prod.snd hw)))⟩

private abbrev G (F : Type) [Field F] (K : Set X) := H F Kᶜ

private abbrev res (h : A ⊆ B) := push (F := F) (compl_subset_compl.mpr h)

private theorem res_res (h : A ⊆ B) (k : B ⊆ C) (z : G F C n) :
    res h n (res k n z) = res (h.trans k) n z := push_push _ _ _

private theorem separate [T2Space X] (ha : IsCompact A) (hb : IsCompact B)
    (hs : Subsingleton (G F (A ∩ B) (n + 1))) (z : G F (A ∪ B) n)
    (h₁ : res subset_union_left n z = 0) (h₂ : res subset_union_right n z = 0) : z = 0 := by
  have aux (U : Set X) (hU : U = Aᶜ ∩ Bᶜ) (a : U ⊆ Aᶜ) (b : U ⊆ Bᶜ)
      (w : H F U n) (ha' : push a n w = 0) (hb' : push b n w = 0) : w = 0 := by
    subst U
    unfold G at hs
    rw [compl_inter] at hs
    exact detect ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl hs w ha' hb'
  exact aux _ (compl_union A B) _ _ z h₁ h₂

private theorem join [T2Space X] (ha : IsCompact A) (hb : IsCompact B)
    (x : G F A n) (y : G F B n) (he : res inter_subset_left n x = res inter_subset_right n y) :
    ∃ z : G F (A ∪ B) n, res subset_union_left n z = x ∧ res subset_union_right n z = y := by
  have aux (U V : Set X) (hU : U = Aᶜ ∩ Bᶜ) (hV : V = Aᶜ ∪ Bᶜ)
      (a : U ⊆ Aᶜ) (b : U ⊆ Bᶜ) (c : Aᶜ ⊆ V) (d : Bᶜ ⊆ V)
      (e : push c n x = push d n y) : ∃ z : H F U n, push a n z = x ∧ push b n z = y := by
    subst U V
    exact glue ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl x y e
  exact aux _ _ (compl_union A B) (compl_inter A B) _ _ _ _ he

private inductive Hull (P : Set X → Prop) : Set X → Prop
  | empty : Hull P ∅
  | union {A B : Set X} : Hull P A → P B → Hull P (A ∪ B)

variable {P : Set X → Prop}

private theorem Hull.compact (h : Hull P A) (hc : ∀ B, P B → IsCompact B) : IsCompact A := by
  induction h with
  | empty => exact isCompact_empty
  | union _ hb ih => exact ih.union (hc _ hb)

omit [TopologicalSpace X] in
private theorem Hull.inter (h : Hull P A) (hb : P B)
    (hi : ∀ U V, P U → P V → P (U ∩ V)) : Hull P (A ∩ B) := by
  induction h with
  | empty => rw [empty_inter]; exact .empty
  | union _ hd ih => rw [union_inter_distrib_right]; exact .union ih (hi _ _ hd hb)

-- Adapt the concrete-cycle presentation in CWHopfSplit to maps between spaces.
section Cycles
open CategoryTheory

variable (F : Type) [Field F] (X : Type u) [TopologicalSpace X]

private abbrev K := concreteSingularChainComplex F X
private abbrev Z (n : ℕ) := LinearMap.ker ((K F X).sc n).g.hom

private def iso (n : ℕ) :=
  singularHomologyIsoConcrete F X n ≪≫ ((K F X).sc n).moduleCatHomologyIso

private def q (n : ℕ) : Z F X n →ₗ[F] SingularHomology F X n :=
  (iso F X n).inv.hom.comp ((K F X).sc n).moduleCatLeftHomologyData.π.hom

private lemma onto (n : ℕ) : Function.Surjective (q F X n) := by
  intro x
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ ((iso F X n).hom x)
  refine ⟨z, ?_⟩
  change (iso F X n).inv (Submodule.Quotient.mk z) = _
  rw [show Submodule.Quotient.mk z = (iso F X n).hom x from hz]
  simp only [ShortComplex.moduleCatLeftHomologyData_H,
      HomologicalComplex.shortComplexFunctor_obj_X₂, HomologicalComplex.shortComplexFunctor_obj_X₃,
      HomologicalComplex.shortComplexFunctor_obj_g, HomologicalComplex.shortComplexFunctor_obj_X₁,
      Iso.hom_inv_id_apply]

private lemma cycle_zero (x : ConcreteChain F X 0) : x ∈ Z F X 0 := by
  have he : ((K F X).sc 0).g = 0 := (K F X).shape _ _ (by simp)
  rw [LinearMap.mem_ker, he]
  rfl

private lemma cycle (n : ℕ) (x : ConcreteChain F X (n + 1)) :
    x ∈ Z F X (n + 1) ↔ concreteBoundary F X n x = 0 := by
  rw [LinearMap.mem_ker]
  change (K F X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) x = 0 ↔ _
  rw [show (ComplexShape.down ℕ).next (n + 1) = n by simp, concreteSingularChainComplex_d_succ]
  rfl

private lemma map_cycle {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (x : Z F X n) :
    ∃ y : Z F Y n, y.val = concreteMapChain F f n x.val ∧
      q F Y n y = singularHomologyMap F f n (q F X n x) := by
  let S := (K F X).sc n
  let T := (K F Y).sc n
  let a := concreteSingularChainMap F f
  let b : S ⟶ T := (HomologicalComplex.shortComplexFunctor _ _ n).map a
  let c := S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap b ≫ T.moduleCatCyclesIso.hom
  refine ⟨c x, ?_, ?_⟩
  · have he : c ≫ T.moduleCatLeftHomologyData.i = S.moduleCatLeftHomologyData.i ≫ b.τ₂ := by
      unfold c
      rw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
        ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    exact congrArg (fun m ↦ m x) he
  have hnat : singularHomologyMap F f n ≫ (singularHomologyIsoConcrete F Y n).hom =
      (singularHomologyIsoConcrete F X n).hom ≫ ShortComplex.homologyMap b :=
    singularHomologyIsoConcrete_naturality F f n
  have he : c ≫ T.moduleCatLeftHomologyData.π ≫ (iso F Y n).inv =
      S.moduleCatLeftHomologyData.π ≫ (iso F X n).inv ≫ singularHomologyMap F f n := by
    apply (cancel_mono (singularHomologyIsoConcrete F Y n).hom).mp
    simp only [iso, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat,
      Iso.inv_hom_id_assoc]
    unfold c
    rw [Category.assoc, Category.assoc, ← ShortComplex.moduleCatCyclesIso_inv_π,
      ← ShortComplex.moduleCatCyclesIso_inv_π_assoc, Iso.hom_inv_id_assoc,
      ShortComplex.homologyπ_naturality]
  exact congrArg (fun m ↦ m x) he

end Cycles

private theorem chain_lift (z : ConcreteChain F A n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ ∀ B : Set X, ∀ h : B ⊆ A, K ⊆ B →
      ∃ w, concreteMapChain F (incl h) n w = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ ↦ ⟨0, map_zero _⟩⟩
  | add a b ha hb =>
    obtain ⟨K, hK, hk, hf⟩ := ha
    obtain ⟨L, hL, hl, hg⟩ := hb
    refine ⟨K ∪ L, hK.union hL, union_subset hk hl, fun B h he ↦ ?_⟩
    obtain ⟨x, hx⟩ := hf B h (subset_union_left.trans he)
    obtain ⟨y, hy⟩ := hg B h (subset_union_right.trans he)
    exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | single s r =>
    refine ⟨range (Subtype.val ∘ s), isCompact_range (continuous_subtypeVal.comp s.continuous),
      range_subset_iff.mpr fun x ↦ (s x).property, fun B h he ↦ ?_⟩
    let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), B) :=
      ⟨fun x ↦ ⟨(s x).val, he (mem_range_self x)⟩,
        (continuous_subtypeVal.comp s.continuous).subtype_mk _⟩
    exact ⟨Finsupp.single f r, by rw [concreteMapChain_single]; rfl⟩

/-- A singular homology class in a subspace comes from any intermediate space
containing a suitable compact subset. -/
public theorem supported (z : SingularHomology F A n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ ∀ B : Set X, ∀ h : B ⊆ A, K ⊆ B →
      ∃ w, singularHomologyMap F ⟨Set.inclusion h, continuous_inclusion h⟩ n w = z := by
  obtain ⟨a, rfl⟩ := onto F A n z
  obtain ⟨K, hK, hk, ha⟩ := chain_lift a.val
  refine ⟨K, hK, hk, fun B h hb ↦ ?_⟩
  obtain ⟨c, hc⟩ := ha B h hb
  have hz : c ∈ Z F B n := by
    cases n with
    | zero => exact cycle_zero F B c
    | succ m =>
      apply (cycle F B m c).mpr
      have hc' := (cycle F A m _).mp a.property
      rw [← hc] at hc'
      apply concreteMapChain_injective F (f := incl h) (Set.inclusion_injective h) m
      rw [map_zero, ← LinearMap.comp_apply, ← concreteBoundary_comp_mapChain]
      exact hc'
  obtain ⟨y, hy, hy'⟩ := map_cycle F B (incl h) n ⟨c, hz⟩
  have he : y = a := Subtype.ext (hy.trans hc)
  exact ⟨q F B n ⟨c, hz⟩, hy'.symm.trans (congrArg (q F A n) he)⟩

private theorem cover_hull (ha : IsCompact A) (hp : ∀ x ∈ A, ∃ B, P B ∧ x ∈ interior B) :
    ∃ L, Hull P L ∧ A ⊆ L := by
  classical
  choose B hb hx using fun x : A ↦ hp x x.property
  obtain ⟨t, ht⟩ := ha.elim_finite_subcover (fun x ↦ interior (B x)) (fun _ ↦ isOpen_interior)
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  refine ⟨⋃ x ∈ t, B x, ?_, ht.trans (iUnion₂_mono fun _ _ ↦ interior_subset)⟩
  clear ht
  induction t using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact .empty
  | @insert a t _ ih => rw [Finset.set_biUnion_insert, union_comm]; exact .union ih (hb a)

end
end TopologyByExample.LocalModels.Fundamental
