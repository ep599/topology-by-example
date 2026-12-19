/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import TopologyByExample.Theorems.CwManifoldCycles
import all TopologyByExample.Theorems.CwManifoldCycles
import TopologyByExample.Theorems.CWCompactTheorems

/-!
# Pointwise detection on compacta in Euclidean space

Radial projection computes the homology of the complement of a compact convex set. For an
arbitrary compact set, approximate by finite unions of compact convex sets and use
Mayer–Vietoris to detect a homology class by its restrictions to the points.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

open Set Topology TopologicalSpace

namespace TopologyByExample.LocalModels.Fundamental

noncomputable section

universe u

variable {F : Type} [Field F]

variable {X : Type u} [TopologicalSpace X] {A B C : Set X} {n : ℕ}

variable {P : Set X → Prop}
-- Regard a homology class on the complement as restricting to smaller compacta.
private def Higher (F : Type) [Field F] (A : Set X) (n : ℕ) := ∀ j, n < j → Subsingleton (G F A j)

private def Detected (F : Type) [Field F] (A : Set X) (n : ℕ) :=
  ∀ z : G F A n, (∀ p ∈ A, ∀ h : {p} ⊆ A, res h n z = 0) → z = 0


private def Basic (F : Type) [Field F] (A : Set X) (n : ℕ) :=
  Higher F A n ∧ ∀ p ∈ A, ∀ h : {p} ⊆ A, Function.Injective (res (F := F) h n)

private theorem higher_empty [ContractibleSpace X] : Higher F (∅ : Set X) n := by
  intro j hj
  unfold G
  rw [compl_empty]
  have : ContractibleSpace (univ : Set X) := (Homeomorph.Set.univ X).contractibleSpace
  exact contractible_singularHomology_subsingleton F (by omega)

-- Keep an extra intersection in the induction hypothesis for the overlap term.
private theorem Hull.higher [T2Space X] [ContractibleSpace X] (h : Hull P A)
    (hc : ∀ B, P B → IsCompact B) (hi : ∀ U V, P U → P V → P (U ∩ V))
    (hh : ∀ B, P B → Higher F B n) : Higher F A n := by
  suffices ∀ B, (B = univ ∨ P B) → Higher F (A ∩ B) n by
    simpa only [subset_univ, inf_of_le_left] using this univ (.inl rfl)
  induction h with
  | empty => intro B _; rw [empty_inter]; exact higher_empty
  | @union A D h hd ih =>
    intro B hb
    have hdb : P (D ∩ B) := by
      rcases hb with rfl | hb
      · rwa [inter_univ]
      · exact hi D B hd hb
    have hab : Hull P (A ∩ B) := by
      rcases hb with rfl | hb
      · rwa [inter_univ]
      · exact h.inter hb hi
    rw [union_inter_distrib_right]
    intro j hj
    constructor
    intro x y
    have hs : Subsingleton (G F ((A ∩ B) ∩ (D ∩ B)) (j+1)) := by
      rw [show A ∩ B ∩ (D ∩ B) = A ∩ (D ∩ B) by grind]
      exact ih _ (.inr hdb) _ (by omega)
    exact sub_eq_zero.mp (separate (hab.compact hc) (hc _ hdb) hs _
      ((ih _ hb j hj).elim _ _) ((hh _ hdb j hj).elim _ _))

private structure Basis (F : Type) [Field F] (U : Set X) (P : Set X → Prop) (n : ℕ) : Prop where
  pos : 0 < n
  compact : ∀ B, P B → IsCompact B
  inter : ∀ B C, P B → P C → P (B ∩ C)
  basic : ∀ B, P B → Basic F B n
  small : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∃ B, P B ∧ x ∈ interior B ∧ B ⊆ V

variable {U : Set X} [T2Space X] [ContractibleSpace X]

omit [ContractibleSpace X] in
private theorem Basis.approx {j : ℕ} (h : Basis F U P n) (ha : IsCompact A) (hs : A ⊆ U)
    (z : G F A j) : ∃ L, Hull (fun B ↦ P B ∧ (A ∩ B).Nonempty) L ∧ ∃ e : A ⊆ L,
      ∃ w, res e j w = z := by
  obtain ⟨K, hk, hka, hl⟩ := supported z
  obtain ⟨L, hL, he⟩ := cover_hull (P := fun B ↦ P B ∧ (A ∩ B).Nonempty ∧ B ⊆ Kᶜ) ha
    (fun x hx ↦ by
      have hx' : x ∈ Kᶜ := fun he ↦ hka he hx
      obtain ⟨B, hb, hv, he⟩ := h.small x (hs hx) Kᶜ (hk.isClosed.isOpen_compl.mem_nhds hx')
      exact ⟨B, ⟨hb, ⟨x, hx, interior_subset hv⟩, he⟩, hv⟩)
  have aux : Hull (fun B ↦ P B ∧ (A ∩ B).Nonempty) L ∧ L ⊆ Kᶜ := by
    clear he
    induction hL with
    | empty => exact ⟨.empty, empty_subset _⟩
    | union _ hb ih => exact ⟨.union ih.1 ⟨hb.1, hb.2.1⟩, union_subset ih.2 hb.2.2⟩
  exact ⟨L, aux.1, he, hl Lᶜ _ (fun _ hx hy ↦ aux.2 hy hx)⟩

omit [TopologicalSpace X] [T2Space X] [ContractibleSpace X] in
private theorem Hull.drop {Q : Set X → Prop} (h : Hull (fun B ↦ P B ∧ Q B) C) : Hull P C := by
  induction h with
  | empty => exact .empty
  | union _ hb ih => exact .union ih hb.1

private theorem Basis.kill (h : Basis F U P n)
    (hL : Hull (fun B ↦ P B ∧ (A ∩ B).Nonempty) C) (w : G F C n)
    (he : ∀ p ∈ A, ∀ k : {p} ⊆ C, res k n w = 0) : w = 0 := by
  induction hL with
  | empty =>
    exact (higher_empty (F := F) (X := X) (n := 0) n h.pos).elim _ _
  | @union C D hc hd ih =>
    have hc' : Hull P C := Hull.drop hc
    have hi := (hc'.inter hd.1 h.inter).higher h.compact h.inter (fun B hb ↦ (h.basic B hb).1)
    apply separate (hc'.compact h.compact) (h.compact D hd.1) (hi _ (by omega))
    · apply ih
      intro p hp k
      rw [res_res]
      exact he p hp _
    · obtain ⟨p, hp, hp'⟩ := hd.2
      apply (h.basic D hd.1).2 p hp' (singleton_subset_iff.mpr hp')
      rw [map_zero, res_res]
      exact he p hp _

private theorem Basis.detect (h : Basis F U P n) (ha : IsCompact A) (hs : A ⊆ U) :
    Detected F A n := by
  intro z hz
  obtain ⟨L, hL, e, w, hw⟩ := h.approx (A := A) (j := n) ha hs z
  have he (p : X) (hp : p ∈ A) (k : {p} ⊆ L) : res k n w = 0 := by
    have e1 : {p} ⊆ A := singleton_subset_iff.mpr hp
    exact (res_res e1 e w).symm.trans ((congrArg (res e1 n) hw).trans (hz p hp e1))
  have hw0 := h.kill (A := A) (C := L) hL w he
  exact hw.symm.trans ((congrArg (res e n) hw0).trans (map_zero _))

open Metric

private abbrev E (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)
private abbrev S (n : ℕ) := Metric.sphere (0 : E.{u} n) 1

private def sphereEq (n : ℕ) : S.{u} n ≃ₜ EuclSphere n :=
  (Homeomorph.ulift.subtype (p := fun x : E.{u} n ↦ x ∈ Metric.sphere 0 1)
    (q := fun y ↦ y ∈ Metric.sphere 0 1) (fun _ ↦ Iff.rfl)).trans
      (CWComplexes.piSphereHomeomorphEuclSphere n)

-- The radial homotopy about a point of a convex compactum misses the compactum.
private theorem radialAvoid {K : Set (E.{u} n)} {p x : E.{u} n} {r : ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ K, ‖z - p‖ < r) (hk : Convex ℝ K) (hp : p ∈ K) (hx : x ∉ K)
    (t : unitInterval) :
    p + ((1 - t.val) * (r / ‖x - p‖) + t.val) • (x - p) ∉ K := by
  have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp hx).symm)
  let a := (1 - t.val) * (r / ‖x - p‖) + t.val
  have ha : 0 ≤ a := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
    (div_nonneg hr.le hn.le)) t.property.1
  intro h
  change p + a • (x - p) ∈ K at h
  by_cases hb : ‖x - p‖ ≤ r
  · have ha' : 1 ≤ a := by
      have hm := mul_le_mul_of_nonneg_left ((one_le_div hn).mpr hb) (sub_nonneg.mpr t.property.2)
      unfold a
      linarith
    have he := (hk.starConvex hp).add_smul_mem h (inv_nonneg.mpr ha)
      (inv_le_one_of_one_le₀ ha')
    rw [inv_smul_smul₀ (zero_lt_one.trans_le ha').ne', add_sub_cancel] at he
    exact hx he
  · have he := hs _ h
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at he
    unfold a at he
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne'] at he
    nlinarith [t.property.1]

private def radial {K : Set (E.{u} n)} {p : E.{u} n} (hp : p ∈ K) :
    C((Kᶜ : Set (E.{u} n)), S.{u} n) := by
  have hne (x : (Kᶜ : Set (E.{u} n))) : ‖x.val - p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp x.property).symm)
  refine ⟨fun x ↦ ⟨‖x.val - p‖⁻¹ • (x.val - p), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hne x)]
  · exact (((continuous_subtypeVal.sub continuous_const).norm.inv₀ hne).smul
      (continuous_subtypeVal.sub continuous_const)).subtype_mk _

private theorem radialBijective (F : Type) [Field F] {K : Set (E.{u} n)} {p : E.{u} n} (hp : p ∈ K)
    (hk : IsCompact K) (hc : Convex ℝ K) (j : ℕ) :
    Function.Bijective (singularHomologyMap F (radial hp) j) := by
  obtain ⟨r, hr⟩ := hk.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := p))).continuousOn
  let R := r + 1
  have hs (z) (hz : z ∈ K) : ‖z - p‖ < R := lt_add_of_le_of_pos (hr z hz) zero_lt_one
  have hR := lt_of_le_of_lt (norm_nonneg _) (hs p hp)
  let f : C(S.{u} n, (Kᶜ : Set (E.{u} n))) :=
    ⟨fun x ↦ ⟨p + R • x.val, by
      intro he
      have := hs _ he
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
        mem_sphere_zero_iff_norm.mp x.property, mul_one] at this
      exact lt_irrefl R this⟩,
      by apply Continuous.subtype_mk; fun_prop⟩
  have h₂ : (radial hp).comp f = ContinuousMap.id _ := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    change ‖p + R • x.val - p‖⁻¹ • (p + R • x.val - p) = x.val
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp x.property, mul_one, inv_smul_smul₀ hR.ne']
  have h₁ : ContinuousMap.Homotopic (f.comp (radial hp)) (ContinuousMap.id _) := by
    have hn (x : unitInterval × (Kᶜ : Set (E.{u} n))) : ‖x.2.val - p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp x.2.property).symm)
    refine ⟨⟨⟨fun x ↦ ⟨_, radialAvoid hR hs hc hp x.2.property x.1⟩, ?_⟩, ?_, ?_⟩⟩
    · apply Continuous.subtype_mk
      have ht : Continuous (fun x : unitInterval × (Kᶜ : Set (E.{u} n)) ↦ x.1.val) :=
        continuous_subtypeVal.comp continuous_fst
      have hd : Continuous (fun x : unitInterval × (Kᶜ : Set (E.{u} n)) ↦ x.2.val - p) :=
        (continuous_subtypeVal.comp continuous_snd).sub continuous_const
      exact continuous_const.add ((((continuous_const.sub ht).mul
        (continuous_const.div hd.norm hn)).add ht).smul hd)
    · intro x
      apply Subtype.ext
      change p + ((1 - (0 : ℝ)) * (R / ‖x.val - p‖) + 0) • (x.val - p) =
        p + R • ‖x.val - p‖⁻¹ • (x.val - p)
      simp only [sub_zero, div_eq_mul_inv, one_mul, add_zero, mul_smul]
    · intro x
      apply Subtype.ext
      change p + ((1 - (1 : ℝ)) * (R / ‖x.val - p‖) + 1) • (x.val - p) = x.val
      simp only [sub_self, zero_mul, zero_add, one_smul, add_sub_cancel]
  let e : ContinuousMap.HomotopyEquiv (Kᶜ : Set (E.{u} n)) (S.{u} n) :=
    ⟨radial hp, f, h₁, by rw [h₂]⟩
  exact (homotopyEquivSingularHomologyEquiv F e j).bijective

variable {K : Set (E.{u} n)} {p : E.{u} n}

private def radialEquiv (F : Type) [Field F] (hk : IsCompact K) (hc : Convex ℝ K)
    (hp : p ∈ K) (j : ℕ) : G F K j ≃ₗ[F] SingularHomology F (EuclSphere n) j :=
  (LinearEquiv.ofBijective (singularHomologyMap F (radial hp) j).hom
    (radialBijective F hp hk hc j)).trans (Homeomorph.singularHomologyEquiv F (sphereEq n) j)

private theorem convexPoint (F : Type) [Field F] (hk : IsCompact K) (hc : Convex ℝ K)
    (hp : p ∈ K) (h : {p} ⊆ K) : Function.Bijective (res (F := F) h n) := by
  have hb := radialBijective F hp hk hc n
  have he : radial hp = (radial (mem_singleton p)).comp (incl (compl_subset_compl.mpr h)) := rfl
  rw [he, singularHomologyMap_comp] at hb
  apply (Function.Bijective.of_comp_iff' (radialBijective F (mem_singleton p)
    isCompact_singleton (convex_singleton _) n) _).mp
  exact hb

private theorem convexBasis (F : Type) [Field F] (hn : 1 ≤ n) :
    Basis F (univ : Set (E.{u} n)) (fun A ↦ IsCompact A ∧ Convex ℝ A) n := by
  refine ⟨hn, fun A h ↦ h.1, fun _ _ a b ↦ ⟨a.1.inter b.1, a.2.inter b.2⟩, ?_, ?_⟩
  · rintro A ⟨ha, hc⟩
    refine ⟨?_, fun p hp h ↦ (convexPoint F ha hc hp h).injective⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact higher_empty
    intro j hj
    have := singularHomology_euclSphere_subsingleton F n hn j (by omega) (by omega)
    exact (radialEquiv F ha hc hp j).toEquiv.subsingleton
  · intro x _ V hv
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
    exact ⟨closedBall x r, ⟨isCompact_closedBall _ _, convex_closedBall _ _⟩,
      mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr), hs⟩

/-- A class in degree one less than the Euclidean dimension on the complement of a
compact set vanishes if it vanishes in the complement of each point of the set. -/
public theorem euclidean_detection {K : Set (ULift.{u} (Fin (n + 1) → ℝ))}
    (hn : 1 ≤ n) (hk : IsCompact K) (z : SingularHomology F (Kᶜ : Set _) n)
    (h : ∀ p ∈ K, ∀ a : {p} ⊆ K, singularHomologyMap F
      ⟨Set.inclusion (compl_subset_compl.mpr a), continuous_inclusion _⟩ n z = 0) :
    z = 0 :=
  (convexBasis F hn).detect hk (subset_univ _) z h

end
end TopologyByExample.LocalModels.Fundamental
