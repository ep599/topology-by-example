/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import all TopologyByExample.Cardinals.Inequalities
public import TopologyByExample.Theorems.CompactHausdorffCore
import all TopologyByExample.Theorems.CozeroComplements
public import TopologyByExample.Theorems.CozeroMore
import all TopologyByExample.Theorems.CozeroMore
public import TopologyByExample.Theorems.TinyBundle061
import all TopologyByExample.Theorems.EngelkingIntegration
import all TopologyByExample.Theorems.EuclideanCharts
import all TopologyByExample.Theorems.MetricRealcompactness
public import TopologyByExample.Theorems.ParacompactRealcompactness
public import TopologyByExample.Theorems.PiBases
public import TopologyByExample.Theorems.PiCharts
import all TopologyByExample.Theorems.PiCharts
public import TopologyByExample.Theorems.RadialMore
public import TopologyByExample.Theorems.SeparationMore
import all TopologyByExample.Theorems.SingularHomologyMayerVietoris
public import TopologyByExample.Theorems.UltranormalAndRealcompact
import Mathlib.Tactic.Lemma

/-!
# `TopologyByExample.Theorems.LeafBundle024`

Sparse DAG bundle of 9 modules preserving tree sparsity for parallel builds.

This file was consolidated by Antigravity (Google's AI model) working under the
direction of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: TopologyByExample.Theorems.PiCharacter
section _Consolidated_001

/-!
# Local π-bases and closed countable sets

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

public section

open Set

namespace TopologyByExample

/-- A countable local π-base at a nonisolated point yields a countable nonclosed set. -/
theorem CountableSetsClosed.discreteTopology_of_countablePiCharacter
    {X : Type*} [TopologicalSpace X] [CountableSetsClosed X] [CountablePiCharacter X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  by_contra hx
  obtain ⟨B, ⟨hb, hr⟩, hc⟩ := CountablePiCharacter.out x
  have he : ∀ V : B, ∃ y ∈ V.val, y ≠ x := by
    intro V
    by_contra! h
    obtain ⟨ho, y, hy⟩ := hb _ V.property
    have eq : V.val = {x} := Subset.antisymm
      (fun z hz ↦ mem_singleton_iff.mpr (h z hz)) (singleton_subset_iff.mpr (h y hy ▸ hy))
    exact hx (eq ▸ ho)
  choose f hf hn using he
  have := hc.to_subtype
  have ho := (CountableSetsClosed.out _ (countable_range f)).isOpen_compl
  obtain ⟨V, hV, hs⟩ := hr _ ho (fun ⟨i, hi⟩ ↦ hn i hi)
  exact hs (hf ⟨V, hV⟩) (mem_range_self _)

end TopologyByExample

end
end _Consolidated_001

-- Source: TopologyByExample.Theorems.PiCharts4
section _Consolidated_002

/-!
# Dimension, cut points and homogeneity of locally Euclidean spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.LocalModels

open Metric Filter

private abbrev Sphere (n : ℕ) := Metric.sphere (0 : Fin (n + 1) → ℝ) 1
private abbrev Punctured (n : ℕ) :=
  {v : Metric.ball (0 : Fin (n + 1) → ℝ) 1 // v.val ≠ 0}

private theorem dimRetract {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : C(Sphere m, Punctured n)) (g : C(Punctured n, Sphere m))
    (he : g.comp f = ContinuousMap.id _) : m = n := by
  by_contra h
  have := singularHomology_euclSphere_subsingleton ℤ n hn m (by omega) h
  let d := (homotopyEquivSingularHomologyEquiv ℤ
    (CWComplexes.puncturedBallHomotopyEquivSphere n) m).trans
      (Homeomorph.singularHomologyEquiv ℤ (CWComplexes.piSphereHomeomorphEuclSphere n) m)
  have : Subsingleton (SingularHomology ℤ (Punctured n) m) := d.toEquiv.subsingleton
  have hs : Subsingleton (SingularHomology ℤ (Sphere m) m) := by
    constructor
    intro x y
    have hfg := congrArg (fun z ↦ singularHomologyMap ℤ g m z)
      (Subsingleton.elim (singularHomologyMap ℤ f m x) (singularHomologyMap ℤ f m y))
    have eq := singularHomologyMap_comp ℤ g f m
    rw [he, singularHomologyMap_id] at eq
    have heq (z : SingularHomology ℤ (Sphere m) m) :
        singularHomologyMap ℤ g m (singularHomologyMap ℤ f m z) = z :=
      congrArg (fun w ↦ w z) eq.symm
    rwa [heq, heq] at hfg
  let e := (Homeomorph.singularHomologyEquiv ℤ (CWComplexes.piSphereHomeomorphEuclSphere m) m
    ).trans (singularHomologyEuclSphereTopEquiv ℤ m hm)
  exact zero_ne_one (e.symm.injective (hs.elim (e.symm 0) (e.symm 1)))

private theorem overlap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e : OpenPartialHomeomorph (Fin (m + 1) → ℝ) (Fin (n + 1) → ℝ))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ e.source) : m = n := by
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨s, hs, hss⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hx)
    (e.continuousAt hx (ball_mem_nhds (e x) hr)))
  let a := s / 2
  have ha : 0 < a := half_pos hs
  let u (z : Sphere m) := a • z.val + x
  have hu (z : Sphere m) : u z ∈ e.source ∩ e ⁻¹' ball (e x) r := by
    apply hss
    rw [mem_ball, dist_eq_norm, show u z = _ from rfl, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ha.le, mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact half_lt_self hs
  let v (z : Sphere m) := r⁻¹ • (e (u z) - e x)
  have hv (z : Sphere m) : v z ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, show v z = _ from rfl, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one, ← dist_eq_norm]
    exact (hu z).2
  have hv0 (z : Sphere m) : v z ≠ 0 := by
    apply smul_ne_zero (inv_ne_zero hr.ne')
    intro h
    have hz := e.injOn (hu z).1 hx (sub_eq_zero.mp h)
    have hz' : a • z.val = 0 := add_right_cancel (hz.trans (zero_add x).symm)
    exact (smul_ne_zero ha.ne' (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp z.property).trans_ne one_ne_zero))) hz'
  let w (y : Punctured n) := r • y.val.val + e x
  have hw (y : Punctured n) : w y ∈ e.target := by
    apply hrt
    rw [mem_ball, dist_eq_norm, show w y = _ from rfl, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp y.val.property)
  let d (y : Punctured n) := e.symm (w y) - x
  have hd (y : Punctured n) : ‖d y‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    have he : w y = e x := (e.right_inv (hw y)).symm.trans (congrArg e (sub_eq_zero.mp h))
    exact (smul_ne_zero hr.ne' y.property) (add_right_cancel (he.trans (zero_add (e x)).symm))
  have hg (y : Punctured n) : ‖d y‖⁻¹ • d y ∈ Sphere m := by
    rw [Sphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hd y)]
  let f : C(Sphere m, Punctured n) := ⟨fun z ↦ ⟨⟨v z, hv z⟩, hv0 z⟩, by
    have hc : Continuous u := by unfold u; fun_prop
    have he := e.continuousOn.comp_continuous hc (fun z ↦ (hu z).1)
    have hv' : Continuous v := by
      change Continuous fun z ↦ r⁻¹ • ((e ∘ u) z - e x)
      exact (continuous_const (y := r⁻¹)).smul (he.sub (continuous_const (y := e x)))
    exact (hv'.subtype_mk _).subtype_mk _⟩
  have hw' : Continuous w := by unfold w; fun_prop
  have hdc : Continuous d := (e.symm.continuousOn.comp_continuous hw' hw).sub continuous_const
  let g : C(Punctured n, Sphere m) := ⟨fun y ↦ ⟨_, hg y⟩,
    ((hdc.norm.inv₀ hd).smul hdc).subtype_mk _⟩
  apply dimRetract hm hn f g
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change ‖d (f z)‖⁻¹ • d (f z) = z.val
  have hwf : w (f z) = e (u z) := by
    change r • r⁻¹ • (e (u z) - e x) + e x = e (u z)
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  have he : d (f z) = a • z.val := by
    unfold d
    rw [hwf, e.left_inv (hu z).1]
    exact add_sub_cancel_right _ _
  rw [he, norm_smul, Real.norm_of_nonneg ha.le, mem_sphere_zero_iff_norm.mp z.property,
    mul_one, inv_smul_smul₀ ha.ne']

variable {X : Type*} [TopologicalSpace X]

private theorem euclideanUnique {m n : ℕ} {x : X}
    (hm : At x (Fin m → ℝ)) (hn : At x (Fin n → ℝ)) : m = n := by
  let base := self (0 : Fin 2 → ℝ)
  obtain ⟨f, hf⟩ := (hm.prod base).change (Fin.appendHomeomorph m 2)
  obtain ⟨g, hg⟩ := (hn.prod base).change (Fin.appendHomeomorph n 2)
  have hx : f (x, 0) ∈ (f.symm.trans g).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨f.map_source hf, by simpa only [mem_preimage, f.left_inv hf] using hg⟩
  exact Nat.succ.inj (overlap (m := m + 1) (n := n + 1) (by omega) (by omega) _ hx)

private theorem interiorMeet {m n : ℕ} {x : X}
    (hm : ModelAt true x m) (hn : ModelAt true x n) :
    ∃ y : X, ModelAt true y m ∧ At y (Fin n → ℝ) := by
  have aux : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ModelAt true y m := by
    cases m with
    | zero =>
      obtain ⟨e, he⟩ := (show At x (Fin 0 → ℝ) from hm)
      exact ⟨e.source, e.open_source.mem_nhds he, fun _ h ↦ ⟨e, h⟩⟩
    | succ k =>
      obtain ⟨e, he⟩ := (show At x ((Fin k → ℝ) × Ici (0 : ℝ)) from hm)
      exact ⟨e.source, e.open_source.mem_nhds he, fun _ h ↦ ⟨e, h⟩⟩
  obtain ⟨U, hu, hs⟩ := aux
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hu
  have h : ModelAt true (⟨x, hx⟩ : V) n := by
    cases n with
    | zero => exact At.pull ho.isOpenEmbedding_subtypeVal hn
    | succ n => exact At.pull ho.isOpenEmbedding_subtypeVal hn
  obtain ⟨y, hy⟩ := exists_interior_chart h
  exact ⟨y.val, hs _ (hv y.property), hy.push ho.isOpenEmbedding_subtypeVal⟩

private theorem halfUnique {m n : ℕ} {x : X}
    (hm : ModelAt true x m) (hn : ModelAt true x n) : m = n := by
  obtain ⟨y, hy, e, he⟩ := interiorMeet hm hn
  have h : ModelAt true (⟨y, he⟩ : e.source) m := by
    cases m with
    | zero => exact At.pull e.open_source.isOpenEmbedding_subtypeVal hy
    | succ m => exact At.pull e.open_source.isOpenEmbedding_subtypeVal hy
  obtain ⟨z, hz⟩ := exists_interior_chart h
  exact euclideanUnique (hz.push e.open_source.isOpenEmbedding_subtypeVal) ⟨e, z.property⟩

private theorem commonDimension {b : Bool} (h : Variable b X) [PreconnectedSpace X] :
    Fixed b X := by
  have localChart (n : ℕ) : IsOpen {x : X | ModelAt b x n} := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    change ModelAt b x n at hx
    cases b with
    | false =>
      obtain ⟨e, he⟩ := (show At x (Fin n → ℝ) from hx)
      exact mem_of_superset (e.open_source.mem_nhds he) fun _ h ↦ ⟨e, h⟩
    | true =>
      cases n with
      | zero =>
        obtain ⟨e, he⟩ := (show At x (Fin 0 → ℝ) from hx)
        exact mem_of_superset (e.open_source.mem_nhds he) fun _ h ↦ ⟨e, h⟩
      | succ k =>
        obtain ⟨e, he⟩ := (show At x ((Fin k → ℝ) × Ici (0 : ℝ)) from hx)
        exact mem_of_superset (e.open_source.mem_nhds he) fun _ h ↦ ⟨e, h⟩
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨0, fun x ↦ isEmptyElim x⟩
  | inr he =>
    obtain ⟨x⟩ := he
    obtain ⟨n, hn⟩ := h.out x
    let S := {y : X | ModelAt b y n}
    have hc : IsClosed S := by
      refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_)
      obtain ⟨m, hm⟩ := h.out y
      refine mem_of_superset ((localChart m).mem_nhds hm) fun z hz hz' ↦ hy ?_
      have eq : m = n := by
        cases b with
        | false => exact euclideanUnique hz hz'
        | true => exact halfUnique hz hz'
      exact show ModelAt b y n from eq ▸ hm
    have heq := IsClopen.eq_univ ⟨hc, localChart n⟩ ⟨x, hn⟩
    exact ⟨n, fun y ↦ show y ∈ S from heq.symm ▸ mem_univ _⟩

/-- Dimension is locally constant on spaces with Euclidean charts. -/
theorem fixedConnected (h : Variable false X) [PreconnectedSpace X] : Fixed false X :=
  commonDimension h

/-- Overlapping half-space charts have overlapping Euclidean interiors. -/
theorem fixedConnectedBoundary (h : Variable true X) [PreconnectedSpace X] : Fixed true X :=
  commonDimension h

private theorem punctured [PreconnectedSpace X] [T1Space X] {p : X} {W : Set X}
    (hw : IsOpen W) (hp : p ∈ W) (hc : IsPreconnected (W \ {p})) :
    IsPreconnected ({p}ᶜ : Set X) := by
  intro U V hu hv hcov hU hV
  by_contra hn
  have meets (A B : Set X) (ha : IsOpen A) (hb : IsOpen B)
      (h : ({p}ᶜ : Set X) ⊆ A ∪ B) (ha' : ({p}ᶜ ∩ A).Nonempty)
      (hd : ¬({p}ᶜ ∩ (A ∩ B)).Nonempty) : ((W \ {p}) ∩ A).Nonempty := by
    obtain ⟨z, hz⟩ := ha'
    obtain ⟨w, _, ⟨hw1, hw2⟩, hw3⟩ := isPreconnected_univ ({p}ᶜ ∩ A) (B ∪ W)
      (isClosed_singleton.isOpen_compl.inter ha) (hb.union hw) (by grind)
      ⟨z, mem_univ _, hz⟩ ⟨p, mem_univ _, .inr hp⟩
    exact ⟨w, ⟨hw3.resolve_left (fun hh ↦ hd ⟨w, hw1, hw2, hh⟩), hw1⟩, hw2⟩
  obtain ⟨x, hx, hx'⟩ := hc U V hu hv (fun _ h ↦ hcov h.2)
    (meets U V hu hv hcov hU hn)
    (meets V U hv hu (union_comm U V ▸ hcov) hV (by rwa [inter_comm V U]))
  exact hn ⟨x, hx.2, hx'⟩

/-- A cut point in a locally Euclidean space of fixed dimension forces line charts. -/
theorem cutOne (h : Fixed false X) [HasCutPoint X] : Charts X ℝ := by
  have := h.variable.local_metric_space
  have := LocallyMetrizableSpace.locally_hausdorff (X := X)
  have := LocallyHausdorffSpace.t1 (X := X)
  obtain ⟨n, hn⟩ := h.out
  by_cases h1 : n = 1
  · subst n
    exact ⟨fun x ↦ (show At x (Fin 1 → ℝ) from hn x).change (Homeomorph.funUnique (Fin 1) ℝ)⟩
  obtain ⟨p, hp⟩ := HasCutPoint.exists_point (X := X)
  obtain ⟨e, he⟩ := (show At p (Fin n → ℝ) from hn p)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  let f := OpenPartialHomeomorph.univBall (e p) r
  let g := f.trans e.symm
  have hg (x) : x ∈ g.source := by
    have hx : x ∈ f.source := by simp only [OpenPartialHomeomorph.univBall_source, mem_univ, f]
    refine ⟨hx, hs ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact f.map_source hx
  have h0 : g 0 = p := by
    change e.symm (f 0) = p
    rw [show f 0 = e p from OpenPartialHomeomorph.univBall_apply_zero _ _, e.left_inv he]
  have hpc : IsPreconnected ({0}ᶜ : Set (Fin n → ℝ)) := by
    by_cases hn0 : n = 0
    · subst n
      exact Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
    have hrank : 1 < Module.rank ℝ (Fin n → ℝ) :=
      Module.one_lt_rank_of_one_lt_finrank (by simp; omega)
    exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected.isPreconnected
  refine (hp (punctured g.open_target (h0 ▸ g.map_source (hg 0)) ?_)).elim
  have him : g '' ({0}ᶜ : Set (Fin n → ℝ)) = g.target \ {p} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g.map_source (hg x), fun h ↦ hx (g.injOn (hg x) (hg 0) (h.trans h0.symm))⟩
    · rintro ⟨hy, hne⟩
      exact ⟨g.symm y, fun h ↦ hne ((g.right_inv hy).symm.trans
        ((congrArg g h).trans h0)), g.right_inv hy⟩
  rw [← him]
  exact hpc.image g (g.continuousOn.mono fun _ _ ↦ hg _)

private theorem moveInBall {n : ℕ} (p q : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hq : q ∈ ball p r) : ∃ f : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      f p = q ∧ ∀ z ∉ closedBall p r, f z = z := by
  let v := r⁻¹ • (q - p)
  let d := fun z ↦ max (r - dist z p) 0
  let f := fun z ↦ z + d z • v
  have hd : LipschitzWith 1 d := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le x y p
  have hv : ‖v‖ < 1 := by
    rw [show v = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_lt_iff₀ hr, mul_one, ← dist_eq_norm]
    exact hq
  let L := ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)
  have hf : ApproximatesLinearOn f (L : _ →L[ℝ] _) univ ‖v‖₊ := by
    intro x _ y _
    change ‖x + d x • v - (y + d y • v) - (x - y)‖ ≤ ‖v‖ * ‖x - y‖
    rw [show x + d x • v - (y + d y • v) - (x - y) = (d x - d y) • v by
          rw [sub_smul]; abel, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hd.dist_le_mul x y) (norm_nonneg _)
  have hc : Subsingleton (Fin n → ℝ) ∨
      ‖v‖₊ < ‖(L.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (Fin n → ℝ) with
    | inl h => exact .inl h
    | inr h =>
      right
      change ‖v‖₊ < ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖₊⁻¹
      rw [ContinuousLinearMap.nnNorm_id, inv_one]
      exact hv
  refine ⟨hf.toHomeomorph f hc, ?_, ?_⟩
  · change f p = q
    simp only [dist_self, sub_zero, max_eq_left hr.le, smul_inv_smul₀ hr.ne', add_sub_cancel, f, d,
        v]
  · intro z hz
    change f z = z
    simp only [max_eq_right (sub_nonpos.mpr (not_le.mp (mt mem_closedBall.mpr hz)).le), zero_smul,
        add_zero, f, d]

private theorem transfer [T2Space X] {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {K : Set Y} (hk : IsCompact K) (hs : K ⊆ e.target)
    (f : Y ≃ₜ Y) (hf : ∀ y ∉ K, f y = y) :
    ∃ g : X ≃ₜ X, ∀ x ∈ e.source, g x = e.symm (f (e x)) := by
  classical
  let F := fun (a : Y ≃ₜ Y) x ↦ if x ∈ e.source then e.symm (a (e x)) else x
  have maps (a : Y ≃ₜ Y) (ha : ∀ y ∉ K, a y = y) {x} (hx : x ∈ e.source) :
      a (e x) ∈ e.target := by
    by_contra hn
    have he := a.injective (ha (a (e x)) (mt (@hs _) hn))
    exact hn (he.symm ▸ e.map_source hx)
  have cont (a : Y ≃ₜ Y) (ha : ∀ y ∉ K, a y = y) : Continuous (F a) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ e.source
    · apply ((e.symm.continuousAt (maps a ha hx)).comp (x := x) (f := a ∘ e)
        (a.continuous.continuousAt.comp (e.continuousAt hx))).congr
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp only [Function.comp_apply, hy, ↓reduceIte, F]
    · have hc := (hk.image_of_continuousOn (e.symm.continuousOn.mono hs)).isClosed
      have hn : x ∉ e.symm '' K := by
        rintro ⟨y, hy, rfl⟩
        exact hx (e.map_target (hs hy))
      apply continuousAt_id.congr
      filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
      by_cases he : y ∈ e.source
      · have hm : e y ∉ K := fun h ↦ hy ⟨e y, h, e.left_inv he⟩
        simp only [id_eq, he, ↓reduceIte, ha _ hm, e.left_inv he, F]
      · simp only [id_eq, he, ↓reduceIte, F]
  have inv (a : Y ≃ₜ Y) (ha : ∀ y ∉ K, a y = y) : Function.LeftInverse (F a.symm) (F a) := by
    intro x
    by_cases hx : x ∈ e.source
    · have ht := maps a ha hx
      simp only [hx, ↓reduceIte, e.map_target ht, e.right_inv ht, Homeomorph.symm_apply_apply,
          e.left_inv hx, F]
    · simp only [hx, ↓reduceIte, F]
  have hi : ∀ y ∉ K, f.symm y = y := fun y hy ↦ f.symm_apply_eq.mpr (hf _ hy).symm
  exact ⟨⟨⟨F f, F f.symm, inv f hf, inv f.symm hi⟩, cont f hf, cont f.symm hi⟩,
    fun x hx ↦ ite_eq_left hx⟩

/-- Chart-supported homeomorphisms move every point to any sufficiently nearby point. -/
theorem homogeneous (h : Fixed false X) [PreconnectedSpace X] [T2Space X] :
    HomogeneousSpace X := by
  obtain ⟨n, hn⟩ := h.out
  suffices OpenOrbitsSpace X from HomeoGroups.openOrbits_connected_homogeneous
  refine ⟨fun x ↦ isOpen_iff_mem_nhds.mpr ?_⟩
  rintro y ⟨a, ha⟩
  obtain ⟨e, he⟩ := (show At y (Fin n → ℝ) from hn y)
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source he))
  filter_upwards [e.open_source.mem_nhds he,
    (e.continuousAt he).preimage_mem_nhds (ball_mem_nhds (e y) hr)] with z hz hz'
  obtain ⟨f, hf, hf'⟩ := moveInBall (e y) (e z) hr hz'
  obtain ⟨g, hg⟩ := transfer e (isCompact_closedBall _ _) hs f hf'
  exact ⟨a.trans g, by rw [Homeomorph.trans_apply, ha, hg y he, hf, e.left_inv hz]⟩

end TopologyByExample.LocalModels

end
end _Consolidated_002

-- Source: TopologyByExample.Theorems.PiClass4
section _Consolidated_003

/-!
# Well orders on countable compact Hausdorff spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Topology TopologicalSpace Set Filter

namespace TopologyByExample.OrdinalTopologySpace

universe u

variable {X : Type u} [τ : TopologicalSpace X]

private theorem of_cuts [CompactSpace X] {Y : Type*} [LinearOrder Y] [WellFoundedLT Y]
    (f : X → Y) (hf : Function.Injective f)
    (ho : ∀ x, IsOpen {y | f y < f x} ∧ IsOpen {y | f x < f y}) :
    OrdinalTopologySpace X := by
  let o := LinearOrder.lift' f hf
  let : LinearOrder X := o
  let t := Preorder.topology X
  have ht : @OrderTopology X t o.toPreorder := ⟨rfl⟩
  have hc : @Continuous X X τ t id := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨x, rfl | rfl⟩
    · exact (ho x).2
    · exact (ho x).1
  have hh : @T2Space X t := by
    let := t
    infer_instance
  let hb := @Continuous.homeoOfEquivCompactToT2 X X τ t _ hh (Equiv.refl X) hc
  have he : τ = t := by
    have h : @Continuous X X t τ id := @Homeomorph.continuous_invFun X X τ t hb
    exact le_antisymm (continuous_id_iff_le.mp hc) (continuous_id_iff_le.mp h)
  clear ht hh hb hc
  unfold t at he
  clear t
  exact ⟨o, InvImage.wf f wellFounded_lt, ⟨he⟩⟩

private theorem rank {U : Set X} (hu : IsOpen U) (h : OrdinalTopologySpace U) :
    ∃ f : X → Ordinal.{u}, U.InjOn f ∧ ∀ x ∈ U,
      IsOpen {y ∈ U | f y < f x} ∧ IsOpen {y ∈ U | f x < f y} := by
  classical
  obtain ⟨o, hw, ht⟩ := h.out
  have : IsWellOrder U (· < ·) := { wf := hw }
  let r (x : U) := Ordinal.typein (· < ·) x
  let f (x : X) := if h : x ∈ U then r ⟨x,h⟩ else 0
  have he (x : U) : f x = r x := by simp only [x.property, ↓reduceDIte, Subtype.coe_eta, f]
  refine ⟨f, fun x hx y hy e ↦ ?_, fun x hx ↦ ?_⟩
  · exact congrArg Subtype.val (Ordinal.typein_injective (α := U) (· < ·)
      ((he ⟨x,hx⟩).symm.trans (e.trans (he ⟨y,hy⟩))))
  · have left : {y ∈ U | f y < f x} = Subtype.val '' Iio (⟨x,hx⟩ : U) := by
      ext y
      by_cases hy : y ∈ U
      · simp only [hx, ↓reduceDIte, mem_ofPred_eq, hy, PrincipalSeg.lt_iff_lt, true_and, mem_image,
          mem_Iio, Subtype.exists, exists_and_right, exists_eq_right, exists_true_left, f, r]
      · simp only [mem_ofPred_eq, hy, false_and, mem_image, mem_Iio, Subtype.exists,
          exists_and_right, exists_eq_right, IsEmpty.exists_iff]
    have right : {y ∈ U | f x < f y} = Subtype.val '' Ioi (⟨x,hx⟩ : U) := by
      ext y
      by_cases hy : y ∈ U
      · simp only [hx, ↓reduceDIte, mem_ofPred_eq, hy, PrincipalSeg.lt_iff_lt, true_and, mem_image,
          mem_Ioi, Subtype.exists, exists_and_right, exists_eq_right, exists_true_left, f, r]
      · simp only [mem_ofPred_eq, hy, false_and, mem_image, mem_Ioi, Subtype.exists,
          exists_and_right, exists_eq_right, IsEmpty.exists_iff]
    rw [left, right]
    exact ⟨hu.isOpenMap_subtypeVal _ isOpen_Iio, hu.isOpenMap_subtypeVal _ isOpen_Ioi⟩

private def good (x : X) := ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ OrdinalTopologySpace U

private theorem patch [CompactSpace X] [T2Space X] [Countable X] [ZeroDimensionalSpace X]
    {K : Set X} (hk : IsClopen K) {p : X} (_hp : p ∈ K)
    (h : ∀ x ∈ K, x ≠ p → good x) : OrdinalTopologySpace K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isClosed.isCompact
  have : Nonempty X := ⟨p⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  have piece (n : ℕ) : ∃ (T : Set X) (r : X → Ordinal.{u}), IsClopen T ∧ p ∉ T ∧
      (e n ∈ K → e n ≠ p → e n ∈ T) ∧ T.InjOn r ∧ ∀ x ∈ T,
      IsOpen {y ∈ T | r y < r x} ∧ IsOpen {y ∈ T | r x < r y} := by
    by_cases hn : e n ∈ K ∧ e n ≠ p
    · obtain ⟨U, hu, hx, ho⟩ := h _ hn.1 hn.2
      obtain ⟨T, ht, hxt, hs⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
        (show e n ∈ U \ {p} from ⟨hx, hn.2⟩) (hu.isOpen.sdiff isClosed_singleton)
      obtain ⟨r, hi, hc⟩ := rank hu.isOpen ho
      have ht' : IsClopen T := ht
      have hsub : T ⊆ U := hs.trans sdiff_subset
      refine ⟨T, r, ht', fun h ↦ (hs h).2 rfl, fun _ _ ↦ hxt, hi.mono hsub, fun x hx ↦ ?_⟩
      obtain ⟨hl, hr⟩ := hc _ (hsub hx)
      have eq (P : X → Prop) : {y ∈ T | P y} = T ∩ {y ∈ U | P y} :=
        Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, hsub h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
      rw [eq, eq]
      exact ⟨ht'.isOpen.inter hl, ht'.isOpen.inter hr⟩
    · exact ⟨∅, fun _ ↦ 0, isClopen_empty, notMem_empty _, fun h h' ↦ (hn ⟨h,h'⟩).elim,
        injOn_empty _, fun _ h ↦ h.elim⟩
  choose T r ht _hpt het hi hc using piece
  let S (n : ℕ) := T n \ ⋃ i ∈ Iio n, T i
  have hs (n : ℕ) : IsClopen (S n) :=
    (ht n).inter ((finite_Iio n).isClopen_biUnion fun i _ ↦ ht i).compl
  have unique {x : X} {i j : ℕ} (hi : x ∈ S i) (hj : x ∈ S j) : i = j :=
    le_antisymm (le_of_not_gt fun h ↦ hi.2 (mem_iUnion₂.mpr ⟨j, h, hj.1⟩))
      (le_of_not_gt fun h ↦ hj.2 (mem_iUnion₂.mpr ⟨i, h, hi.1⟩))
  have cover (x : X) (hx : x ∈ K) (hxp : x ≠ p) : ∃ n, x ∈ S n := by
    have hex : ∃ n, x ∈ T n := by
      obtain ⟨n, rfl⟩ := he x
      exact ⟨n, het n hx hxp⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro h
    obtain ⟨k, hk, h'⟩ := mem_iUnion₂.mp h
    exact Nat.find_min hex hk h'
  let key (x : X) : WithTop ℕ ×ₗ Ordinal.{u} :=
    if h : ∃ i, x ∈ S i then toLex (↑h.choose, r h.choose x) else toLex (⊤, 0)
  have val {x : X} {i : ℕ} (hx : x ∈ S i) : key x = toLex (↑i, r i x) := by
    have hex : ∃ n, x ∈ S n := ⟨i, hx⟩
    simp only [key, dite_eq_left hex, unique hex.choose_spec hx]
  have top {x : X} (hx : ¬∃ n, x ∈ S n) : key x = toLex (⊤,0) := by simp only [hx, ↓reduceDIte, key]
  apply of_cuts (fun x : K ↦ key x.val)
  · intro x y hxy
    change key x.val = key y.val at hxy
    apply Subtype.ext
    by_cases hx : ∃ i, x.val ∈ S i
    · obtain ⟨i, hi'⟩ := hx
      rw [val hi'] at hxy
      by_cases hy : ∃ j, y.val ∈ S j
      · obtain ⟨j, hj⟩ := hy
        rw [val hj] at hxy
        simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Nat.cast_inj] at hxy
        obtain ⟨rfl, e⟩ := hxy
        exact hi _ hi'.1 hj.1 e
      rw [top hy] at hxy
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, WithTop.natCast_ne_top,
          false_and] at hxy
    have hx' := not_not.mp (mt (cover _ x.property) hx)
    refine hx'.trans (not_not.mp (mt (cover _ y.property) ?_)).symm
    rintro ⟨i, hi⟩
    rw [top hx, val hi] at hxy
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, WithTop.top_ne_natCast,
        false_and] at hxy
  · intro x
    suffices IsOpen {y | key y < key x.val} ∧ IsOpen {y | key x.val < key y} from
      ⟨this.1.preimage continuous_subtypeVal, this.2.preimage continuous_subtypeVal⟩
    by_cases hx : ∃ i, x.val ∈ S i
    · obtain ⟨i, hxi⟩ := hx
      obtain ⟨hl, hr⟩ := hc _ _ hxi.1
      have left : {y | key y < key x.val} =
          (⋃ j ∈ Iio i, S j) ∪ (S i ∩ {y ∈ T i | r i y < r i x.val}) := by
        ext y
        rw [mem_ofPred, val hxi, mem_union, mem_iUnion₂]
        by_cases hy : ∃ j, y ∈ S j
        · obtain ⟨j, hy⟩ := hy
          rw [val hy, Prod.Lex.toLex_lt_toLex]
          refine (or_congr WithTop.coe_lt_coe (and_congr WithTop.coe_eq_coe Iff.rfl)).trans ?_
          simp only [mem_Iio, mem_inter_iff, mem_ofPred]
          constructor
          · rintro (hj | ⟨rfl, he⟩)
            · exact Or.inl ⟨j, hj, hy⟩
            · exact Or.inr ⟨hy, hy.1, he⟩
          · rintro (⟨k, hk, hyk⟩ | ⟨hi, -, hh⟩)
            · exact Or.inl (unique hyk hy ▸ hk)
            · obtain rfl := unique hi hy
              exact Or.inr ⟨rfl, hh⟩
        · rw [top hy]
          simp [Prod.Lex.toLex_lt_toLex, show ∀ j, y ∉ S j from not_exists.mp hy]
      have right : {y | key x.val < key y} =
          (⋃ j ∈ Iic i, S j)ᶜ ∪ (S i ∩ {y ∈ T i | r i x.val < r i y}) := by
        ext y
        rw [mem_ofPred, val hxi, mem_union, mem_compl_iff, mem_iUnion₂]
        by_cases hy : ∃ j, y ∈ S j
        · obtain ⟨j, hy⟩ := hy
          rw [val hy, Prod.Lex.toLex_lt_toLex]
          refine (or_congr WithTop.coe_lt_coe (and_congr WithTop.coe_eq_coe Iff.rfl)).trans ?_
          simp only [mem_Iic, mem_inter_iff, mem_ofPred]
          constructor
          · rintro (hj | ⟨rfl, he⟩)
            · refine Or.inl ?_
              rintro ⟨k, hk, hyk⟩
              exact hj.not_ge (unique hyk hy ▸ hk)
            · exact Or.inr ⟨hy, hy.1, he⟩
          · rintro (h | ⟨hi, -, hh⟩)
            · exact Or.inl (lt_of_not_ge fun h' ↦ h ⟨j,h',hy⟩)
            · obtain rfl := unique hi hy
              exact Or.inr ⟨rfl, hh⟩
        · rw [top hy]
          simp [Prod.Lex.toLex_lt_toLex, show ∀ j, y ∉ S j from not_exists.mp hy]
      rw [left, right]
      exact ⟨(isOpen_biUnion fun j _ ↦ (hs j).isOpen).union ((hs i).isOpen.inter hl),
        ((finite_Iic i).isClosed_biUnion fun j _ ↦ (hs j).isClosed).isOpen_compl.union
          ((hs i).isOpen.inter hr)⟩
    · have left : {y | key y < key x.val} = ⋃ i, S i := by
        ext y
        rw [mem_ofPred, top hx, mem_iUnion]
        by_cases hy : ∃ j, y ∈ S j
        · obtain ⟨j, hj⟩ := hy
          rw [val hj]
          exact iff_of_true (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (WithTop.coe_lt_top _)))
            ⟨j, hj⟩
        · simp only [top hy, lt_self_iff_false, hy]
      have right : {y | key x.val < key y} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y
        rw [mem_ofPred, top hx]
        by_cases hy : ∃ j, y ∈ S j
        · obtain ⟨j, hj⟩ := hy
          simp only [val hj, Prod.Lex.toLex_lt_toLex, not_top_lt, WithTop.top_ne_natCast,
              false_and, or_self, not_false_eq_true]
        · simp only [top hy, lt_self_iff_false, not_false_eq_true]
      rw [left, right]
      exact ⟨isOpen_iUnion fun i ↦ (hs i).isOpen, isOpen_empty⟩

/-- Every countable compact Hausdorff space admits a compatible well order. -/
theorem countableCompact [CompactSpace X] [T2Space X] [Countable X] :
    OrdinalTopologySpace X := by
  classical
  rcases isEmpty_or_nonempty X with he | ⟨x⟩
  · exact of_cuts (fun _ ↦ (0 : ℕ)) (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
  have : ScatteredSpace X := CompactHausdorff.compact_t2_countable_scattered
  have : TotallyDisconnectedSpace X := inferInstance
  have : ZeroDimensionalSpace X := inferInstance
  have hall : ∀ y : X, good y := by
    by_contra! h
    obtain ⟨y, hy⟩ := h
    obtain ⟨p, hp, U, hu, hs⟩ :=
      ScatteredSpace.exists_isolated (s := {y | ¬good y}) ⟨y,hy⟩
    obtain ⟨K, hk, hpk, hku⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hu
    exact hp ⟨K, hk, hpk, patch hk hpk fun z hz hzp ↦
      Classical.byContradiction fun he ↦ hzp (hs ⟨hku hz, he⟩)⟩
  exact (Homeomorph.ordinalTopology_iff (Homeomorph.Set.univ X)).mp
    (patch isClopen_univ (mem_univ x.some) fun y _ _ ↦ hall y)

end TopologyByExample.OrdinalTopologySpace

end
end _Consolidated_003

-- Source: TopologyByExample.Theorems.PiEmbed4
section _Consolidated_004

/-!
# Euclidean embeddings of topological manifolds

We separate pairs of compact chart pieces by a Baire category argument.
The smooth approximations take place in the model space alone.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.LocalModels

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

private abbrev Rn (n : ℕ) := Fin n → ℝ

private def Patch (n : ℕ) (A : Set X) : Prop :=
  IsCompact A ∧ ∃ i : A → Rn n, Continuous i ∧ Function.Injective i

private theorem smoothOnPatch {A : Set X} (h : Patch n A) (f : C(X, Rn (n + n + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : A → Rn n) (g : Rn n → Rn (n + n + 1)), Continuous i ∧ Differentiable ℝ g ∧
      ∀ x : A, dist (g (i x)) (f x) < ε := by
  obtain ⟨hc, i, hi, hinj⟩ := h
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨F, hF⟩ := (f.restrict A).exists_extension' (hi.isClosedEmbedding hinj)
  obtain ⟨g, hg, hgf, -⟩ :=
    F.continuous.exists_contDiff_approx 1 continuous_const (fun _ ↦ hε)
  refine ⟨i, g, hi, hg.differentiable (by simp), fun x ↦ ?_⟩
  have hx : F (i x) = f x := congrFun hF x
  exact hx ▸ hgf (i x)

private def separates (m : ℕ) (A B : Set X) : Set C(X, Rn m) :=
  {f | Disjoint (f '' A) (f '' B)}

private theorem open_separates (m : ℕ) {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    IsOpen (separates m A B) := by
  refine isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
  obtain ⟨U, V, ho, ho', hU, hV, hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hA.image f.continuous) (hB.image f.continuous) hf
  filter_upwards [(ContinuousMap.isOpen_setOfPred_mapsTo hA ho).mem_nhds
    (show MapsTo f A U from mapsTo_iff_image_subset.mpr hU),
    (ContinuousMap.isOpen_setOfPred_mapsTo hB ho').mem_nhds
      (show MapsTo f B V from mapsTo_iff_image_subset.mpr hV)] with g hg hg'
  exact hd.mono (mapsTo_iff_image_subset.mp hg) (mapsTo_iff_image_subset.mp hg')

private theorem dense_separates [CompactSpace X] [T2Space X] {A B : Set X}
    (hA : Patch n A) (hB : Patch n B) (hd : Disjoint A B) :
    Dense (separates (n + n + 1) A B) := by
  refine Metric.dense_iff.mpr fun f ε hε ↦ ?_
  obtain ⟨i, g, hi, hg, hgf⟩ := smoothOnPatch hA f (half_pos hε)
  obtain ⟨j, h, hj, hh, hhf⟩ := smoothOnPatch hB f (half_pos hε)
  have hdif : Differentiable ℝ (fun p : Rn n × Rn n ↦ h p.2 - g p.1) :=
    (hh.comp differentiable_snd).sub (hg.comp differentiable_fst)
  have hdim : Module.finrank ℝ (Rn n × Rn n) < Module.finrank ℝ (Rn (n + n + 1)) := by
    simp only [Rn, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        lt_add_iff_pos_right, Order.lt_one_iff]
  obtain ⟨v, hv, hv'⟩ := Metric.dense_iff.mp
    (hdif.dense_compl_range_of_finrank_lt_finrank hdim) 0 _ (half_pos hε)
  let := isCompact_iff_compactSpace.mp hA.1
  let := isCompact_iff_compactSpace.mp hB.1
  let e : A ⊕ B → X := Sum.elim Subtype.val Subtype.val
  have he : IsClosedEmbedding e := by
    refine Continuous.isClosedEmbedding (continuous_sum_dom.mpr
      ⟨continuous_subtypeVal, continuous_subtypeVal⟩) (Sum.elim_injective.mpr
        ⟨Subtype.val_injective, Subtype.val_injective, fun a b hab ↦ ?_⟩)
    exact disjoint_left.mp hd a.property (hab.symm ▸ b.property)
  let δ : C(A ⊕ B, Rn (n + n + 1)) :=
    ⟨Sum.elim (fun x ↦ g (i x) + v - f x) (fun y ↦ h (j y) - f y), continuous_sum_dom.mpr
      ⟨((hg.continuous.comp hi).add continuous_const).sub (f.continuous.comp continuous_subtypeVal),
       (hh.continuous.comp hj).sub (f.continuous.comp continuous_subtypeVal)⟩⟩
  have hδ : ∀ z, δ z ∈ ball 0 ε := by
    rintro (x | y)
    · change dist (g (i x) + v - f x) 0 < ε
      rw [dist_zero_right, ← dist_eq_norm]
      have hv'' : dist v 0 < ε / 2 := hv
      apply lt_of_le_of_lt (dist_triangle _ (g (i x)) _)
      simpa only [dist_self_add_left,
          dist_zero_right] using (add_lt_add hv'' (hgf x)).trans_le (add_halves ε).le
    · change dist (h (j y) - f y) 0 < ε
      rw [dist_zero_right, ← dist_eq_norm]
      exact (hhf y).trans (half_lt_self hε)
  let : TietzeExtension (ball (0 : Rn (n + n + 1)) ε) := by
    have e' := (OpenPartialHomeomorph.univBall (0 : Rn (n + n + 1)) ε).toHomeomorphSourceTarget
    rw [OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.univBall_target _ hε] at e'
    exact .of_homeo (e'.symm.trans (Homeomorph.Set.univ _))
  obtain ⟨d, hd', heq⟩ := δ.exists_extension_forall_mem he hδ
  refine ⟨f + d, ?_, ?_⟩
  · apply (ContinuousMap.dist_lt_iff hε).mpr
    intro x
    simpa only [ContinuousMap.add_apply, dist_comm, dist_self_add_right,
        dist_zero] using (show dist (d x) 0 < ε from hd' x)
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hdx : d x = g (i ⟨x, hx⟩) + v - f x :=
      DFunLike.congr_fun heq (Sum.inl (⟨x, hx⟩ : A))
    have hdy : d y = h (j ⟨y, hy⟩) - f y :=
      DFunLike.congr_fun heq (Sum.inr (⟨y, hy⟩ : B))
    simp only [ContinuousMap.add_apply, hdx, hdy, add_sub_cancel] at hyx
    apply hv'
    refine ⟨(i ⟨x, hx⟩, j ⟨y, hy⟩), ?_⟩
    exact sub_eq_iff_eq_add'.mpr hyx

private theorem compact_embedding [CompactSpace X] [T2Space X] {S : Set (Set X)}
    (hc : S.Countable) (hp : ∀ A ∈ S, Patch n A)
    (hb : ∀ x : X, ∀ U, x ∈ U → IsOpen U → ∃ A ∈ S, x ∈ A ∧ A ⊆ U) :
    EuclideanEmbeddable X := by
  let := hc.to_subtype
  let I := {p : S × S // Disjoint p.1.val p.2.val}
  let D : I → Set C(X, Rn (n + n + 1)) :=
    fun p ↦ separates _ p.val.1.val p.val.2.val
  have hD : Dense (⋂ p, D p) :=
    dense_iInter_of_isOpen (fun p ↦ open_separates _ (hp _ p.val.1.property).1
      (hp _ p.val.2.property).1) (fun p ↦ dense_separates (hp _ p.val.1.property)
      (hp _ p.val.2.property) p.property)
  obtain ⟨f, hf⟩ := hD.nonempty
  refine ⟨Fin (n + n + 1), inferInstance, f, (f.continuous.isClosedEmbedding ?_).isEmbedding⟩
  intro x y hxy
  by_contra h
  obtain ⟨U, V, ho, ho', hx, hy, hd⟩ := t2_separation h
  obtain ⟨A, hA, ha, hau⟩ := hb x U hx ho
  obtain ⟨B, hB, hb', hbv⟩ := hb y V hy ho'
  have hdis : Disjoint (f '' A) (f '' B) :=
    mem_iInter.mp hf ⟨(⟨A, hA⟩, ⟨B, hB⟩), hd.mono hau hbv⟩
  exact disjoint_left.mp hdis ⟨x, ha, rfl⟩ ⟨y, hb', hxy.symm⟩

/-- Every second-countable Hausdorff topological manifold embeds in Euclidean space. -/
theorem Manifold.euclideanEmbeddable (h : Manifold false X) : EuclideanEmbeddable X := by
  have : T2Space X := h.2.1
  have : SecondCountableTopology X := h.2.2
  have : LocallyCompactSpace X := h.withBoundary.1.variable.locally_compact
  obtain ⟨n, hn⟩ := h.1.out
  let c : X → OnePoint X := (↑)
  have hc : IsEmbedding c := OnePoint.isOpenEmbedding_coe.isEmbedding
  let F : Set (Set (OnePoint X)) :=
    insert {OnePoint.infty} ((fun V ↦ c '' closure V) '' countableBasis X)
  have hF : F.Countable := ((countable_countableBasis X).image _).insert _
  refine EuclideanEmbeddable.of_embedding hc
    (compact_embedding (S := {A ∈ F | Patch n A}) (hF.mono (sep_subset _ _))
      (fun A hA ↦ hA.2) ?_)
  intro z U hz ho
  cases z with
  | infty =>
    refine ⟨{OnePoint.infty}, ⟨mem_insert _ _, isCompact_singleton,
      fun _ ↦ 0, continuous_const, ?_⟩, rfl, singleton_subset_iff.mpr hz⟩
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  | coe x =>
    obtain ⟨e, he⟩ := (show At x (Rn n) from hn x)
    obtain ⟨K, hK, hx, hk⟩ := exists_compact_subset
      (e.open_source.inter (ho.preimage hc.continuous)) (show x ∈ _ from ⟨he, hz⟩)
    obtain ⟨V, hV, hxv, hv⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open hx isOpen_interior
    have hVK := closure_minimal (hv.trans interior_subset) hK.isClosed
    have hs := hVK.trans (hk.trans inter_subset_left)
    refine ⟨c '' closure V, ⟨mem_insert_of_mem _ ⟨V, hV, rfl⟩,
      (hK.of_isClosed_subset isClosed_closure hVK).image hc.continuous, ?_⟩,
      ⟨x, subset_closure hxv, rfl⟩, image_subset_iff.mpr (hVK.trans (hk.trans inter_subset_right))⟩
    let i := (hc.homeomorphImage (closure V)).symm
    refine ⟨fun z ↦ e (i z), (continuousOn_iff_continuous_domRestrict.mp
      (e.continuousOn.mono hs)).comp i.continuous, ?_⟩
    intro a b hab
    exact i.injective (Subtype.ext (e.injOn (hs (i a).property) (hs (i b).property) hab))

end TopologyByExample.LocalModels

end
end _Consolidated_004

-- Source: TopologyByExample.Theorems.PiOrdinalCozero
section _Consolidated_006

/-!
# Cozero complements on ordinal spaces

At a boundary point outside a cozero set the open sets defining the complementary
zero set supply a countable cofinal sequence below the point. This allows induction
on the initial segments to show that the exterior is cozero.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

public section

open Set Topology

namespace TopologyByExample.OrdinalTopologySpace

variable {X : Type*} [TopologicalSpace X]

private theorem countable_union {S : Set X} (hs : S.Countable) (f : X → Set X)
    (hf : ∀ x ∈ S, IsCozero (f x)) : IsCozero (⋃ x ∈ S, f x) := by
  rw [← sUnion_image]
  exact isCozero_sUnion (hs.image f) (forall_mem_image.mpr hf)

section
variable [LinearOrder X] [WellFoundedLT X] [OrderTopology X]

private theorem initial_clopen (x : X) : IsClopen (Iic x) :=
  ⟨isClosed_Iic, (show IsLowerSet (Iic x) from fun _ _ h h' ↦ h.trans h').isOpen⟩

private theorem exterior_initial {U : Set X} (hu : IsCozero U) (x : X) :
    IsCozero ((closure U)ᶜ ∩ Iic x) := by
  let V := (closure U)ᶜ
  have hv : IsOpen V := isClosed_closure.isOpen_compl
  apply wellFounded_lt.induction x
  intro a ih
  by_cases hl : ∃ y, y < a
  · have step (W : Set X) (ho : IsOpen W) (ha : a ∈ W) (hd : W ⊆ V ∨ Disjoint W V) :
        IsCozero (V ∩ Iic a) := by
      obtain ⟨b, hb, hs⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds ha) hl
      have hc : IsClopen (Ioc b a) := by
        rw [show Ioc b a = (Iic b)ᶜ ∩ Iic a by ext; simp]
        exact (initial_clopen b).compl.inter (initial_clopen a)
      rcases hd with h | h
      · have he : V ∩ Iic a = (V ∩ Iic b) ∪ Ioc b a := by
          have ht := hs.trans h
          ext y
          simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ioc]
          grind
        rw [he]
        exact CozeroMore.union (ih b hb) (clopen_zero hc.compl)
      · have he : V ∩ Iic a = V ∩ Iic b := by
          have hd := disjoint_left.mp (h.mono_left hs)
          ext y
          simp only [mem_inter_iff, mem_Iic]
          grind
        exact he.symm ▸ ih b hb
    by_cases ha : a ∈ V
    · exact step V hv ha (.inl Subset.rfl)
    by_cases hU : a ∈ U
    · exact step U hu.isOpen hU (.inr (disjoint_left.mpr fun _ h hn ↦ hn (subset_closure h)))
    obtain ⟨W, ho, he⟩ := (CozeroMore.gdelta hu).eq_iInter_nat
    have ham : a ∈ ⋂ n, W n := he ▸ hU
    choose b hb hs using fun n ↦ exists_Ioc_subset_of_mem_nhds
      ((ho n).mem_nhds (mem_iInter.mp ham n)) hl
    have hcover : V ∩ Iic a = ⋃ y ∈ range b, V ∩ Iic y := by
      refine Subset.antisymm ?_ (iUnion₂_subset ?_)
      · rintro z ⟨hz, hza⟩
        have hzt : z < a := lt_of_le_of_ne hza fun h ↦ ha (h ▸ hz)
        have hao : IsOpen (Ioc z a) := isOpen_Ioi.inter (initial_clopen a).2
        obtain ⟨w, hw, hwu⟩ := mem_closure_iff.mp (not_not.mp ha) _ hao ⟨hzt, le_rfl⟩
        by_contra hn
        apply (show w ∈ Uᶜ from he.symm ▸ mem_iInter.mpr fun n ↦ hs n
          ⟨lt_trans (lt_of_not_ge fun h ↦ hn (mem_iUnion₂.mpr
            ⟨b n, mem_range_self n, hz, h⟩)) hw.1, hw.2⟩)
        exact hwu
      · rintro _ ⟨n, rfl⟩
        exact inter_subset_inter_right _ (Iic_subset_Iic.mpr (hb n).le)
    change IsCozero (V ∩ Iic a)
    rw [hcover]
    exact countable_union (countable_range b) _ (forall_mem_range.mpr fun n ↦ ih _ (hb n))
  · have hc : IsClopen (V ∩ Iic a) := by
      by_cases ha : a ∈ V
      · have hsub : Iic a ⊆ V := fun y hy ↦
          (le_antisymm hy (le_of_not_gt fun h ↦ hl ⟨y, h⟩)).symm ▸ ha
        rw [inter_eq_self_of_subset_right hsub]
        exact initial_clopen _
      · have he : V ∩ Iic a = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
          ha ((le_antisymm hy.2 (le_of_not_gt fun h ↦ hl ⟨y, h⟩)) ▸ hy.1)
        rw [he]
        exact isClopen_empty
    exact clopen_zero hc.compl

private theorem exterior {U : Set X} (hu : IsCozero U) : IsCozero (closure U)ᶜ := by
  let V := (closure U)ᶜ
  by_cases hb : ∀ s : Set X, s.Countable → BddAbove s
  · obtain ⟨a, -⟩ := hb ∅ countable_empty
    have : Nonempty X := ⟨a⟩
    let := WellFoundedLT.toOrderBot X
    let := WellFoundedLT.conditionallyCompleteLinearOrderBot X
    by_cases h : BddAbove Uᶜ
    · obtain ⟨b, h⟩ := h
      have hs : V ⊆ Iic b := fun _ hy ↦ h (fun hz ↦ hy (subset_closure hz))
      change IsCozero V
      rw [← inter_eq_self_of_subset_left hs]
      exact exterior_initial hu b
    have hbound : BddAbove U := CozeroMore.bounded hb hu id fun K hk hs ↦
      CozeroMore.disjoint_bounded hb hk hu.isOpen.isClosed_compl
        (disjoint_left.mpr fun _ hx hy ↦ hy (hs hx)) h
    obtain ⟨b, h⟩ := hbound
    have hs : closure U ⊆ Iic b := closure_minimal h isClosed_Iic
    have he : V = (V ∩ Iic b) ∪ (Iic b)ᶜ := by unfold V; grind
    change IsCozero V
    rw [he]
    exact CozeroMore.union (exterior_initial hu b) (clopen_zero (initial_clopen b).compl.compl)
  push Not at hb
  obtain ⟨s, hs, h⟩ := hb
  have he : V = ⋃ y ∈ s, V ∩ Iic y := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp h x
    exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy.le⟩
  change IsCozero V
  rw [he]
  exact countable_union hs _ fun x _ ↦ exterior_initial hu x

end

/-- The exterior of any cozero set in a well order is a cozero complement. -/
theorem cozeroComplemented [h : OrdinalTopologySpace X] : CozeroComplementedSpace X := by
  obtain ⟨o, hw, ht⟩ := h.out
  constructor
  intro U hu
  refine ⟨_, exterior hu, disjoint_left.mpr (fun _ h hn ↦ hn (subset_closure h)), fun x ↦ ?_⟩
  by_cases hx : x ∈ closure U
  · exact closure_mono subset_union_left hx
  exact subset_closure (.inr hx)

end TopologyByExample.OrdinalTopologySpace

end
end _Consolidated_006

-- Source: TopologyByExample.Theorems.PiOrdinals
section _Consolidated_007

/-!
# Well orders with the order topology

Initial segments with a last point are compact open sets. In particular a countable
set bounded above has compact closure, and there is a dichotomy between countable
compactness and a countable compact cover.

This file was written by Codex (OpenAI's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample.OrdinalTopologySpace

variable {X : Type*} [TopologicalSpace X]

section
variable [LinearOrder X] [WellFoundedLT X] [OrderTopology X]

private theorem open_initial (x : X) : IsOpen (Iic x) :=
  (show IsLowerSet (Iic x) from fun _ _ h h' ↦ h.trans h').isOpen

/-- For each open cover of a closed initial segment, one member covers a tail
and the remaining initial segment admits a finite subcover by induction. -/
theorem compact_initial (x : X) : IsCompact (Iic x) := by
  apply wellFounded_lt.induction x
  intro x ih
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_Iic.mpr le_rfl))
  by_cases he : ∃ y, y < x
  · obtain ⟨y, hy, ht⟩ := exists_Ioc_subset_of_mem_nhds ((ho i).mem_nhds hi) he
    obtain ⟨F, hf⟩ := (ih y hy).elim_finite_subcover U ho ((Iic_subset_Iic.mpr hy.le).trans hc)
    refine ⟨insert i F, fun z hz ↦ ?_⟩
    rcases le_or_gt z y with h | h
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hf h)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hzj⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, ht ⟨h, hz⟩⟩
  · refine ⟨{i}, fun y hy ↦ mem_iUnion₂.mpr ⟨i, by simp only [Finset.mem_singleton], ?_⟩⟩
    exact (le_antisymm hy (le_of_not_gt fun h ↦ he ⟨y, h⟩)).symm ▸ hi

private theorem based (x : X) : RadialMore.Based (𝓝 x) := by
  by_cases he : ∃ y, y < x
  · have : Nonempty (Iio x) := ⟨⟨he.choose, he.choose_spec⟩⟩
    apply RadialMore.based (B := fun y : Iio x ↦ Ioc y.val x)
    refine ⟨hasBasis_iff.mpr fun U ↦ ⟨fun hu ↦ ?_, ?_⟩,
      fun _ _ h _ hz ↦ ⟨lt_of_le_of_lt h hz.1, hz.2⟩⟩
    · obtain ⟨y, hy, hs⟩ := exists_Ioc_subset_of_mem_nhds hu he
      exact ⟨⟨y, hy⟩, trivial, hs⟩
    · rintro ⟨y, -, hy⟩
      exact mem_of_superset ((isOpen_Ioi.inter (open_initial x)).mem_nhds
        ⟨y.property, le_rfl⟩) hy
  · have hs : Iic x = {x} := by
      ext y
      exact ⟨fun hy ↦ le_antisymm hy (le_of_not_gt fun h ↦ he ⟨y, h⟩), fun h ↦ le_of_eq h⟩
    have ho := open_initial x
    rw [hs] at ho
    rw [(isOpen_singleton_iff_nhds_eq_pure _).mp ho]
    exact RadialMore.based_countable _

private theorem cc_of_bounded (hb : ∀ s : Set X, s.Countable → BddAbove s) :
    CountablyCompactSpace X := by
  apply isCountablyCompact_univ_iff.mp
  apply isCountablyCompact_iff_seq_clusterPt.mpr
  intro u _
  obtain ⟨x, hx⟩ := hb _ (countable_range u)
  obtain ⟨a, -, ha⟩ := isCountablyCompact_iff_seq_clusterPt.mp
    (compact_initial x).isCountablyCompact u (.of_forall fun n ↦ hx (mem_range_self n))
  exact ⟨a, trivial, ha⟩

end

/-- Initial segments give compact neighbourhoods. -/
theorem weak [h : OrdinalTopologySpace X] : WeaklyLocallyCompactSpace X := by
  obtain ⟨o, hw, ht⟩ := h.out
  exact ⟨fun x ↦ ⟨Iic x, compact_initial x, (open_initial x).mem_nhds le_rfl⟩⟩

/-- Left intervals give a well-ordered decreasing neighbourhood basis. -/
theorem wellBased [h : OrdinalTopologySpace X] : RadialMore.WellBased X := by
  obtain ⟨o, hw, ht⟩ := h.out
  exact ⟨based⟩

/-- Use a finite ordinal or the natural numbers. -/
theorem of_discrete [Countable X] [DiscreteTopology X] : OrdinalTopologySpace X := by
  cases finite_or_infinite X with
  | inl h =>
    let := Fintype.ofFinite X
    exact (Homeomorph.ordinalTopology_iff (Fintype.equivFin X).toHomeomorphOfDiscrete).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  | inr h =>
    obtain ⟨e⟩ : Nonempty (X ≃ ℕ) := nonempty_equiv_of_countable
    exact (Homeomorph.ordinalTopology_iff e.toHomeomorphOfDiscrete).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩

/-- The compact initial segments are sequentially compact, hence finite. -/
theorem discrete [h : OrdinalTopologySpace X] [SequentiallyDiscreteSpace X] :
    DiscreteTopology X := by
  obtain ⟨o, hw, ht⟩ := h.out
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have : CompactSpace (Iic x) := isCompact_iff_compactSpace.mp (compact_initial x)
  have : SeqCompactSpace (Iic x) :=
    seqCompactSpace_of_exists_linearOrder ⟨inferInstance, inferInstance⟩
  have : SequentiallyDiscreteSpace (Iic x) :=
    ⟨fun u y hu ↦ (SequentiallyDiscreteSpace.eventually_eq_of_tendsto _ _
      (continuous_subtypeVal.continuousAt.tendsto.comp hu)).mono fun _ h ↦ Subtype.ext h⟩
  have : Finite (Iic x) := SequentiallyDiscreteSpace.finite
  exact isOpen_singleton_of_finite_mem_nhds x ((open_initial x).mem_nhds le_rfl) (toFinite _)

/-- A countable cofinal family yields a compact cover. Otherwise countable compactness
and full normality imply compactness. -/
theorem sigmaCompact [h : OrdinalTopologySpace X] [FullyT4Space X] : SigmaCompactSpace X := by
  obtain ⟨o, hw, ht⟩ := h.out
  by_cases hb : ∀ s : Set X, s.Countable → BddAbove s
  · have := cc_of_bounded hb
    have := compactSpace_of_countablyCompactSpace_of_fullyT4Space (X := X)
    infer_instance
  push Not at hb
  obtain ⟨s, hs, hu⟩ := hb
  have he : ⋃ x ∈ s, Iic x = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨x, hx, hy⟩ := not_bddAbove_iff.mp hu y
    exact mem_iUnion₂.mpr ⟨x, hx, hy.le⟩
  exact ⟨he ▸ isSigmaCompact_biUnion hs (fun x _ ↦ (compact_initial x).isSigmaCompact)⟩


section
variable [LinearOrder X] [hw : WellFoundedLT X] [OrderTopology X]

private theorem uncountable_segment (hn : ¬ Countable X) :
    ∃ B : Set X, ¬B.Countable ∧ CountablyCompactSpace B ∧ ¬CompactSpace B ∧
      ∀ x ∈ B, (Iic x).Countable := by
  let B := {x : X | (Iic x).Countable}
  have hB : ¬B.Countable := by
    intro hb
    apply hn
    by_cases he : Bᶜ.Nonempty
    · let m := hw.min Bᶜ he
      have hm : m ∉ B := hw.min_mem Bᶜ he
      exact (hm ((hb.insert m).mono fun x hx ↦ (eq_or_ne x m).imp_right fun h ↦
        by_contra fun h' ↦ hw.not_lt_min Bᶜ h' (lt_of_le_of_ne hx h))).elim
    · exact countable_univ_iff.mp (hb.mono fun x _ ↦ by_contra fun h ↦ he ⟨x, h⟩)
  have hbound (S : Set X) (hs : S.Countable) (hsb : S ⊆ B) : ∃ y ∈ B, ∀ x ∈ S, x < y := by
    have hc := hs.biUnion (fun x hx ↦ (show (Iic x).Countable from hsb hx))
    obtain ⟨y, hy, hny⟩ := Set.not_subset.mp (show ¬B ⊆ ⋃ x ∈ S, Iic x from
      fun h ↦ hB (hc.mono h))
    exact ⟨y, hy, fun x hx ↦ lt_of_not_ge fun h ↦ hny (mem_iUnion₂.mpr ⟨x, hx, h⟩)⟩
  refine ⟨B, hB, ?_, ?_, fun _ hx ↦ hx⟩
  · apply isCountablyCompact_iff_countablyCompactSpace.mp
    apply isCountablyCompact_iff_seq_clusterPt.mpr
    intro u hu
    obtain ⟨y, hy, h⟩ := hbound (range u ∩ B) (countable_range u |>.mono inter_subset_left)
      inter_subset_right
    obtain ⟨a, ha, hac⟩ := isCountablyCompact_iff_seq_clusterPt.mp
      (compact_initial y).isCountablyCompact u (hu.mono fun n hn ↦
        (h _ ⟨mem_range_self n, hn⟩).le)
    exact ⟨a, (show (Iic y).Countable from hy).mono (Iic_subset_Iic.mpr ha), hac⟩
  · intro hc
    obtain ⟨x, hx, hmax⟩ := (isCompact_iff_compactSpace.mpr hc).exists_isGreatest
      (ne_empty_iff_nonempty.mp fun h ↦ hB (h ▸ countable_empty))
    exact hB ((show (Iic x).Countable from hx).mono hmax)

private theorem countable_of_gdelta [GDeltaSpace X] : Countable X := by
  by_contra hn
  obtain ⟨B, hb, hc, -, hi⟩ := uncountable_segment hn
  have : GDeltaSpace B := GDeltaSpace.of_isInducing IsInducing.subtypeVal
  have : CountableSpread B := GDeltaSpace.countableSpread fun s hs ↦ by
    obtain ⟨x, -, hx⟩ := CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
      (subset_univ s) (fun hf ↦ hs hf.countable)
    exact ⟨x, hx⟩
  have hgt (x : B) : (Ioi x).Nonempty := by
    by_contra he
    exact hb ((hi x x.property).mono fun y hy ↦ le_of_not_gt fun h ↦ he ⟨⟨y, hy⟩, h⟩)
  let f (x : B) := wellFounded_lt.min (Ioi x) (hgt x)
  have hlt (x : B) : x < f x := wellFounded_lt.min_mem (Ioi x) (hgt x)
  have hle {x y : B} (h : x < y) : f x ≤ y :=
    le_of_not_gt fun hn ↦ wellFounded_lt.not_lt_min _ h hn
  have hdis : IsDiscrete (range f) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨x, rfl⟩
    let U := (Subtype.val : B → X) ⁻¹' Ioi x.val ∩ Subtype.val ⁻¹' Iic (f x).val
    refine ⟨U, (isOpen_Ioi.preimage continuous_subtypeVal).inter
      ((open_initial _).preimage continuous_subtypeVal), Set.Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨⟨hlt x, le_rfl⟩, mem_range_self x⟩)⟩
    exact fun y hy ↦ le_antisymm hy.1.2 (hle hy.1.1)
  have hm : StrictMono f := fun x y h ↦ (hle h).trans_lt (hlt y)
  have := (CountableSpread.out _ hdis).to_subtype
  exact hb (countable_coe_iff.mp (Equiv.ofInjective f hm.injective).injective.countable)

end

/-- A Gδ ordinal space cannot contain the uncountable initial segment of countable ordinals. -/
theorem countable_gdelta [h : OrdinalTopologySpace X] [GDeltaSpace X] : Countable X := by
  obtain ⟨o, hw, ht⟩ := h.out
  exact countable_of_gdelta

/-- Hereditary paracompactness rules out the noncompact countably compact initial segment. -/
theorem countable_paracompact [h : OrdinalTopologySpace X] [HereditarilyParacompactSpace X] :
    Countable X := by
  obtain ⟨o, hw, ht⟩ := h.out
  by_contra hn
  obtain ⟨B, -, hc, hnc, -⟩ := uncountable_segment hn
  have := HereditarilyParacompactSpace.out B
  exact hnc compactSpace_of_paracompactSpace_of_countablyCompactSpace

/-- Hereditary realcompactness rules out the noncompact countably compact initial segment. -/
theorem countable_realcompact [h : OrdinalTopologySpace X] [HereditarilyRealcompactSpace X] :
    Countable X := by
  obtain ⟨o, hw, ht⟩ := h.out
  by_contra hn
  obtain ⟨B, -, hc, hnc, -⟩ := uncountable_segment hn
  exact not_hereditaryRealcompact_of_embedding hnc IsEmbedding.subtypeVal ‹_›

end TopologyByExample.OrdinalTopologySpace

end
end _Consolidated_007

-- Source: TopologyByExample.Theorems.PiReal4
section _Consolidated_008

/-!
# Realcompactness below measurable cardinals

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Topology TopologicalSpace Filter Set Cardinal

namespace TopologyByExample.PiReal4

universe u

variable {X : Type u} [τ : TopologicalSpace X]

/-- A countably complete ultrafilter on a realcompact metrizable space converges
and contains the zero fibre of the distance to its limit. -/
theorem metric_small [MetrizableSpace X] [RealcompactSpace X] : BelowMeasurable X := by
  let := metrizableSpaceMetric X
  constructor
  intro F hF
  have hr : BelowMeasurable ℝ :=
    BelowMeasurable.two_continuum (mk_real.le.trans (cantor _).le)
  have h : RealConvergent (F : Filter X) := by
    intro f
    obtain ⟨r, h⟩ := BelowMeasurable.fiber F hF hr f
    exact ⟨r, tendsto_nhds_of_eventually_eq h⟩
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_realcompactSpace continuous_id
  obtain ⟨r, he⟩ := BelowMeasurable.fiber F hF hr (fun y ↦ dist y x)
  have ht : Tendsto (fun y ↦ dist y x) (F : Filter X) (𝓝 r) := tendsto_nhds_of_eventually_eq he
  have hz : r = dist x x := tendsto_nhds_unique ht (hx.dist tendsto_const_nhds)
  rw [dist_self] at hz
  exact ⟨x, mem_of_superset he (fun y hy ↦ dist_eq_zero.mp ((show dist y x = r from hy).trans hz))⟩

/-- A coarser metrizable topology on each subspace gives hereditary realcompactness. -/
theorem submetric_real [SubmetrizableSpace X] [hX : BelowMeasurable X]
    (h : CompletelyRegularSpace X ∧ T2Space X) : HereditarilyRealcompactSpace X := by
  have := h.1
  refine ⟨fun D ↦ ?_⟩
  obtain ⟨t, hle, ht⟩ := (SatV3.submetrizableSpace_subtype D).exists_metrizable_le
  have hm : ∃ m : MetricSpace D, m.toUniformSpace.toTopologicalSpace = t :=
    ⟨@metrizableSpaceMetric D t ht, rfl⟩
  obtain ⟨m, rfl⟩ := hm
  have hr := @realcompactSpace_of_metrizable_of_belowMeasurable D
    m.toUniformSpace.toTopologicalSpace
    ht (BelowMeasurable.of_injective Subtype.val_injective hX)
  exact @realcompactSpace_of_continuous_injective_metric D _ D m hr _ id
    (@continuous_id_of_le D _ m.toUniformSpace.toTopologicalSpace hle) Function.injective_id

/-- Apply the paracompact realcompactness theorem to each subspace. -/
theorem para_real [HereditarilyParacompactSpace X] [T2Space X] [h : BelowMeasurable X] :
    HereditarilyRealcompactSpace X := by
  refine ⟨fun D ↦ ?_⟩
  have := HereditarilyParacompactSpace.out D
  exact realcompactSpace_of_paracompact_of_belowMeasurable
    (BelowMeasurable.of_injective Subtype.val_injective h)

private theorem graph [T35Space X] {M : Type u} [TopologicalSpace M] [MetrizableSpace M]
    {f : X → M} (hf : Continuous f) (hi : Function.Injective f) :
    IsClosedEmbedding (fun x ↦ (f x, realEvaluation x)) := by
  let e (x : X) := (f x, realEvaluation x)
  refine ⟨IsEmbedding.of_comp (hf.prodMk continuous_realEvaluation) continuous_snd
    isEmbedding_realEvaluation, isClosed_of_closure_subset ?_⟩
  rintro ⟨y, z⟩ hz
  have : NeBot (comap e (𝓝 (y, z))) := by
    apply comap_neBot
    intro U hU
    obtain ⟨_, hy, x, rfl⟩ := mem_closure_iff_nhds.mp hz U hU
    exact ⟨x, hy⟩
  let F := Ultrafilter.of (comap e (𝓝 (y, z)))
  have ht : Tendsto e (F : Filter X) (𝓝 (y, z)) := tendsto_iff_comap.mpr (Ultrafilter.of_le _)
  have he : Tendsto realEvaluation (F : Filter X) (𝓝 z) := ht.snd_nhds
  have hr : RealConvergent (F : Filter X) := fun g ↦ ⟨z g, tendsto_pi_nhds.mp he g⟩
  have htf : Tendsto f (F : Filter X) (𝓝 y) := ht.fst_nhds
  obtain ⟨x, rfl⟩ := hr.mem_range_of_tendsto hf htf
  refine ⟨x, Prod.ext rfl (funext fun g ↦ ?_)⟩
  have hg : Tendsto g (F : Filter X) (𝓝 (z g)) := tendsto_pi_nhds.mp he g
  obtain ⟨w, hw⟩ := hr.mem_range_of_tendsto (hf.prodMk g.continuous) (htf.prodMk_nhds hg)
  obtain rfl := hi (congrArg Prod.fst hw)
  exact congrArg Prod.snd hw

private theorem complete_graph [T35Space X] {M : Type u} [TopologicalSpace M] [MetrizableSpace M]
    {f : X → M} (hf : Continuous f) (hi : Function.Injective f) : DieudonneCompleteSpace X := by
  have : ParacompactSpace M := paracompactSpace_of_pseudoMetrizableSpace
  obtain ⟨u, he, hu⟩ := (SatC.dieudonneComplete_of_paracompact_t2 (X := M)).out
  cases he
  let := u
  have h := graph hf hi
  let e (x : X) := (f x, realEvaluation x)
  let v := UniformSpace.comap e inferInstance
  refine ⟨v, h.isEmbedding.eq_induced.symm, ?_⟩
  let := v
  have hv : IsUniformInducing e := ⟨rfl⟩
  exact hv.completeSpace h.isClosed_range.isComplete

/-- Adjoining an injective metric coordinate to real evaluation gives a closed embedding
into a product admitting a complete uniformity. -/
theorem submetric_dieudonne [hs : SubmetrizableSpace X] (h : CompletelyRegularSpace X ∧ T2Space X) :
    DieudonneCompleteSpace X := by
  obtain ⟨hr, ht⟩ := h
  have : T35Space X := ⟨⟩
  obtain ⟨t, hle, hm⟩ := hs.exists_metrizable_le
  exact @complete_graph X τ _ X t hm id (@continuous_id_of_le X τ t hle) Function.injective_id

omit τ in
private theorem indexed_small [h : BelowMeasurable X] (A : Set (Set X))
    (hn : ∀ a ∈ A, a.Nonempty) (hd : A.PairwiseDisjoint id) : BelowMeasurable A := by
  choose p hp using fun a : A ↦ hn _ a.property
  apply BelowMeasurable.of_injective (f := p) _ h
  intro a b he
  by_contra hne
  exact disjoint_left.mp (hd a.property b.property (fun e ↦ hne (Subtype.ext e)))
    (hp a) (he.symm ▸ hp b)

private theorem family_at [T2Space X] {x : X} (hx : ¬ IsOpen ({x} : Set X)) :
    ∃ A : Set (Set X), A.PairwiseDisjoint id ∧
      (∀ a ∈ A, IsOpen a ∧ a.Nonempty ∧ x ∉ closure a) ∧ x ∈ closure (⋃₀ A) := by
  obtain ⟨A, ha, hd, hm⟩ := Cardinals.exists_maximal_pairwiseDisjoint_subset
    {a : Set X | IsOpen a ∧ a.Nonempty ∧ x ∉ closure a}
  refine ⟨A, hd, fun _ h ↦ ha h, ?_⟩
  by_contra hn
  obtain ⟨y, hy, hyx⟩ := not_subset.mp (show ¬ (closure (⋃₀ A))ᶜ ⊆ {x} from
    fun hs ↦ hx ((subset_antisymm hs (singleton_subset_iff.mpr hn)) ▸
      isClosed_closure.isOpen_compl))
  obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := t2_separation (show y ≠ x from hyx)
  let w := u ∩ (closure (⋃₀ A))ᶜ
  have hc : x ∉ closure w := fun he ↦ closure_minimal
    (show w ⊆ vᶜ from fun _ h ↦ disjoint_left.mp huv h.1)
    hv.isClosed_compl he hxv
  have hw : w ∈ A := hm _ ⟨hu.inter isClosed_closure.isOpen_compl, ⟨y, hyu, hy⟩, hc⟩
    fun a h ↦ disjoint_left.mpr fun _ hz hz' ↦ hz.2 (subset_closure ⟨a, h, hz'⟩)
  exact hy (subset_closure ⟨w, hw, hyu, hy⟩)

/-- A disjoint family accumulating at a nonisolated point would carry a free
countably complete ultrafilter. -/
theorem extremal_discrete [T2Space X] [ExtremallyDisconnected X] [PSpace X]
    [BelowMeasurable X] : DiscreteTopology X := by
  classical
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  by_contra hx
  obtain ⟨A, hd, ha, hc⟩ := family_at hx
  obtain ⟨F, hF, hl⟩ := mem_closure_iff_ultrafilter.mp hc
  obtain ⟨y, a, hy, -⟩ := Filter.nonempty_of_mem (show ⋃₀ A ∈ (F : Filter X) from hF)
  have : Nonempty A := ⟨⟨a, hy⟩⟩
  have hm (y : X) (hy : y ∈ ⋃₀ A) : ∃ a : A, y ∈ a.val := by
    obtain ⟨a, ha, hya⟩ := hy
    exact ⟨⟨a, ha⟩, hya⟩
  choose! p hp using hm
  let G := F.map p
  let V (s : Set A) := ⋃ i ∈ s, i.val
  have ho (s : Set A) : IsOpen (closure (V s)) :=
    ExtremallyDisconnected.open_closure _ (isOpen_biUnion fun i _ ↦ (ha _ i.property).1)
  have hg (s : Set A) (hs : s ∈ G) : x ∈ closure (V s) := by
    apply mem_closure_iff_ultrafilter.mpr
    refine ⟨F, ?_, hl⟩
    exact mem_of_superset (inter_mem hF (Ultrafilter.mem_map.mp hs)) fun z hz ↦
      mem_iUnion₂.mpr ⟨p z, hz.2, hp _ hz.1⟩
  have meet (S : Set (Set A)) (hs : S.Countable) (hm : ∀ s ∈ S, s ∈ G) :
      (⋂₀ S).Nonempty := by
    have := hs.to_subtype
    have hW : IsOpen (⋂ s : S, closure (V s)) :=
      PSpace.isOpen_of_isGδ _ (IsGδ.iInter fun s ↦ (ho s).isGδ)
    obtain ⟨z, hz, b, hb, hzb⟩ := mem_closure_iff_nhds.mp hc _
      (hW.mem_nhds (mem_iInter.mpr fun s ↦ hg _ (hm _ s.property)))
    refine ⟨⟨b, hb⟩, mem_sInter.mpr fun s hs ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hz ⟨s, hs⟩) _
      ((ha b hb).1.mem_nhds hzb)
    obtain ⟨c, hcs, hwc⟩ := mem_iUnion₂.mp hw'
    have he : c = ⟨b, hb⟩ := Subtype.ext (by
      by_contra hn
      exact disjoint_left.mp (hd c.property hb hn) hwc hw)
    exact he ▸ hcs
  have ci : CountableInterFilter (G : Filter A) := by
    constructor
    intro S hs hm
    by_contra hn
    obtain ⟨b, hb⟩ := meet (insert (⋂₀ S)ᶜ S) (hs.insert _) (by
      rintro _ (rfl | h)
      · exact Ultrafilter.compl_mem_iff_notMem.mpr hn
      exact hm _ h)
    rw [sInter_insert] at hb
    exact hb.1 hb.2
  obtain ⟨b, hb⟩ := (indexed_small A (fun _ h ↦ (ha _ h).2.1) hd).out G ci
  exact (ha _ b.property).2.2 (by simpa only [V, biUnion_singleton] using hg _ hb)


private theorem small_uniformity {Y : Type*} [u : UniformSpace Y] {V : Set (Y × Y)}
    (hv : V ∈ uniformity Y) :
    ∃ v : UniformSpace Y, u.uniformity ≤ v.uniformity ∧ V ∈ v.uniformity ∧
      v.uniformity.IsCountablyGenerated := by
  let I := {s : Set (Y × Y) // s ∈ uniformity Y}
  have step (s : I) : ∃ t : I, t.val ⊆ s.val ∧ t.val ⊆ Prod.swap ⁻¹' s.val ∧
      SetRel.comp t.val t.val ⊆ s.val := by
    obtain ⟨t, ht, hs, hc⟩ := comp_symm_of_uniformity s.property
    have hsub : t ⊆ s.val := fun ⟨a,b⟩ h ↦ hc ⟨b, h, refl_mem_uniformity ht⟩
    exact ⟨⟨t, ht⟩, hsub, fun ⟨a,b⟩ h ↦ hsub (hs h), hc⟩
  choose next hle hsym hcomp using step
  let U : ℕ → I := Nat.rec ⟨V, hv⟩ (fun _ ↦ next)
  let B (n : ℕ) := (U n).val
  have ha : Antitone B := antitone_nat_of_succ_le fun n ↦ hle (U n)
  let b : FilterBasis (Y × Y) := ⟨range B, range_nonempty _, by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨_, mem_range_self (max i j), subset_inter (ha (le_max_left _ _))
      (ha (le_max_right _ _))⟩⟩
  let c := UniformSpace.Core.mkOfBasis b
    (by rintro _ ⟨i,rfl⟩ y; exact refl_mem_uniformity (U i).property)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_, mem_range_self (i+1), hsym (U i)⟩)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_, mem_range_self (i+1), hcomp (U i)⟩)
  have hb : b.filter.HasBasis (fun _ ↦ True) B := by
    apply hasBasis_iff.mpr
    intro W
    rw [b.hasBasis.mem_iff]
    exact ⟨by rintro ⟨_, ⟨i,rfl⟩, hi⟩; exact ⟨i, trivial, hi⟩,
      by rintro ⟨i, -, hi⟩; exact ⟨_, mem_range_self i, hi⟩⟩
  exact ⟨UniformSpace.ofCore c, hb.ge_iff.mpr (fun i _ ↦ (U i).property),
    hb.mem_iff.mpr ⟨0, trivial, Subset.rfl⟩, hb.isCountablyGenerated⟩

private theorem countable_cauchy {Y : Type*} [UniformSpace Y]
    [(uniformity Y).IsCountablyGenerated] [h : BelowMeasurable Y] {F : Filter Y}
    [F.NeBot] (hf : RealConvergent F) : Cauchy F := by
  have : (uniformity (SeparationQuotient Y)).IsCountablyGenerated := by
    rw [SeparationQuotient.uniformity_eq]
    infer_instance
  have : MetrizableSpace (SeparationQuotient Y) := UniformSpace.metrizableSpace
  have : RealcompactSpace (SeparationQuotient Y) :=
    realcompactSpace_of_metrizable_of_belowMeasurable
      (BelowMeasurable.of_injective (Function.injective_surjInv SeparationQuotient.surjective_mk) h)
  obtain ⟨_, ht⟩ := hf.exists_tendsto_of_realcompactSpace SeparationQuotient.continuous_mk
  have hu : IsUniformInducing (SeparationQuotient.mk : Y → _) :=
    ⟨SeparationQuotient.comap_mk_uniformity⟩
  exact hu.cauchy_map_iff.mp ht.cauchy_map

private theorem map_real {Y Z : Type*} [UniformSpace Y] [UniformSpace Z] {F : Filter Y}
    (h : RealConvergent F) {f : Y → Z} (hf : UniformContinuous f) :
    RealConvergent (F.map f) := fun g ↦ h ⟨g ∘ f, g.continuous.comp hf.continuous⟩

private theorem uniform_real {Y : Type*} [u : UniformSpace Y] [CompleteSpace Y] [T0Space Y]
    [h : BelowMeasurable Y] : RealcompactSpace Y := by
  have : T35Space Y := ⟨⟩
  refine RealcompactSpace.of_real_ultrafilters fun F hf ↦ ?_
  apply cauchy_iff_exists_le_nhds.mp
  refine cauchy_iff.mpr ⟨inferInstance, fun V hv ↦ ?_⟩
  obtain ⟨v, hle, hm, hg⟩ := small_uniformity hv
  have hu : @UniformContinuous Y Y u v id := by
    change Tendsto id u.uniformity v.uniformity
    exact tendsto_id.mono_right hle
  have hr : @RealConvergent Y v.toTopologicalSpace (F : Filter Y) :=
    @map_real Y Y u v _ hf id hu
  exact (@cauchy_iff Y v (F : Filter Y) |>.mp
    (@countable_cauchy Y v hg h _ _ hr)).2 _ hm

/-- A complete uniformity detects realcompactness below every measurable cardinal. -/
theorem real_of_complete [T0Space X] [BelowMeasurable X] [h : DieudonneCompleteSpace X] :
    RealcompactSpace X := by
  obtain ⟨u, he, hu⟩ := h.out
  cases he
  let := u
  exact uniform_real

private theorem near_countable {ι : Type*} [Countable ι] {p : C(X, ℝ) → ℝ}
    (hp : p ∈ closure (range realEvaluation)) (A : ι → Set X) (ha : ∀ x, ∃ i, x ∈ A i) :
    ∃ i, p ∈ closure (realEvaluation '' A i) := by
  by_contra! hn
  choose g hg hz ho using fun i ↦ CompletelyRegularSpace.completely_regular_isOpen p
    _ isClosed_closure.isOpen_compl (hn i)
  obtain ⟨F, hf⟩ := exists_real_ultrafilter_of_mem_evaluation_closure hp
  have hr : RealConvergent (F : Filter X) := fun f ↦ ⟨p f, tendsto_pi_nhds.mp hf f⟩
  let f (x : X) (i : ι) := (g i (realEvaluation x) : ℝ)
  have hfc : Continuous f := continuous_pi fun i ↦
    continuous_subtypeVal.comp ((hg i).comp continuous_realEvaluation)
  have ht : Tendsto f (F : Filter X) (𝓝 (fun i ↦ (g i p : ℝ))) :=
    tendsto_pi_nhds.mpr fun i ↦ ((continuous_subtypeVal.comp (hg i)).tendsto p).comp hf
  obtain ⟨x, hx⟩ := hr.mem_range_of_tendsto hfc ht
  obtain ⟨i, hi⟩ := ha x
  have h1 := ho i (show realEvaluation x ∈ ((closure (realEvaluation '' A i))ᶜ)ᶜ from
    not_not.mpr (subset_closure (mem_image_of_mem _ hi)))
  have he : g i (realEvaluation x) = g i p := Subtype.ext (congrFun hx i)
  exact one_ne_zero (h1.symm.trans (he.trans (hz i)))

private def low (V : Set (Set X)) (k : ℕ) : Set X :=
  {x | ∀ s : Finset (Set X), (∀ v ∈ s, v ∈ V ∧ x ∈ v) → s.card ≤ k}

private theorem low_closed {V : Set (Set X)} (ho : ∀ v ∈ V, IsOpen v) (k : ℕ) :
    IsClosed (low V k) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ ∀ s : Finset (Set X), (∀ v ∈ s, v ∈ V ∧ x ∈ v) → s.card ≤ k at hx
  push Not at hx
  obtain ⟨s, hs, hgt⟩ := hx
  have hm : (⋂ v ∈ s, v) ∈ 𝓝 x := (isOpen_biInter_finset fun v hv ↦
    ho _ (hs v hv).1).mem_nhds (mem_iInter₂.mpr fun v hv ↦ (hs v hv).2)
  exact mem_of_superset hm fun y hy h ↦ hgt.not_ge
    (h s fun v hv ↦ ⟨(hs v hv).1, mem_iInter₂.mp hy v hv⟩)

private theorem exact_level {V : Set (Set X)} (ho : ∀ v ∈ V, IsOpen v)
    {k : ℕ} {H : Set X} (h : H ⊆ low V (k + 1)) (hn : ∀ x ∈ H, x ∉ low V k) :
    IsLocallyConstant (fun x : H ↦ {v ∈ V | x.val ∈ v}) := by
  classical
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro W
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he := hn x x.property
  change ¬ ∀ s : Finset (Set X), (∀ v ∈ s, v ∈ V ∧ x.val ∈ v) → s.card ≤ k at he
  push Not at he
  obtain ⟨s, hs, hgt⟩ := he
  have hs' (y : H) (hy : ∀ v ∈ s, y.val ∈ v) : {v ∈ V | y.val ∈ v} = ↑s := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ⟨(hs v hv).1, hy v hv⟩⟩
    by_contra hne
    have hle := h y.property (insert v s) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | h'
      · exact hv
      exact ⟨(hs _ h').1, hy _ h'⟩)
    rw [Finset.card_insert_of_notMem hne] at hle
    omega
  have hm : (⋂ v ∈ s, v) ∈ 𝓝 x.val := (isOpen_biInter_finset fun v hv ↦
    ho _ (hs v hv).1).mem_nhds (mem_iInter₂.mpr fun v hv ↦ (hs v hv).2)
  refine mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hm) fun y hy ↦ ?_
  exact (hs' y (mem_iInter₂.mp hy)).trans ((hs' x (fun _ h ↦ (hs _ h).2)).symm.trans hx)

private theorem large_fiber {Y : Type*} (hy : BelowMeasurable Y) {f : X → Y}
    (hc : IsLocallyConstant f) {F : Filter X} [F.NeBot] (hf : RealConvergent F) :
    ∃ y, {x | f x = y} ∈ F := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  have : RealcompactSpace Y := realcompactSpace_iff_belowMeasurable_of_discrete.mpr hy
  obtain ⟨y, ht⟩ := hf.exists_tendsto_of_realcompactSpace hc.continuous
  exact ⟨y, ht (isOpen_discrete _ |>.mem_nhds (mem_singleton y))⟩

private theorem near_member [NormalSpace X] [hb : BelowMeasurable X]
    {p : C(X, ℝ) → ℝ} {V : Set (Set X)} (ho : ∀ v ∈ V, IsOpen v)
    (hv : ⋃₀ V = Set.univ) (hn : ∃ k, p ∈ closure (realEvaluation '' low V k)) :
    ∃ v ∈ V, p ∈ closure (realEvaluation '' v) := by
  classical
  have hz : low V 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨v, h, h'⟩ := mem_sUnion.mp (hv.symm ▸ mem_univ x)
    have he := hx {v} (by simpa only [Finset.mem_singleton, forall_eq] using And.intro h h')
    simp only [Finset.card_singleton, nonpos_iff_eq_zero, one_ne_zero] at he
  have hp := Nat.find_spec hn
  have hm := fun k (h : k < Nat.find hn) ↦ Nat.find_min hn h
  generalize Nat.find hn = n at hm hp
  cases n with
  | zero => simp only [hz, image_empty, finite_empty, Finite.isClosed, IsClosed.closure_eq,
      mem_empty_iff_false] at hp
  | succ k =>
    obtain ⟨K, hk, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset
      (isClosed_closure.isOpen_compl.mem_nhds (hm k (Nat.lt_succ_self k)))
    let H := low V (k + 1) ∩ realEvaluation ⁻¹' K
    have hh : IsClosed H := (low_closed ho _).inter (hcl.preimage continuous_realEvaluation)
    have hne : ∀ x ∈ H, x ∉ low V k := fun x hx he ↦
      hsub hx.2 (subset_closure (mem_image_of_mem _ he))
    let e (x : H) := realEvaluation x.val
    have : NeBot (comap e (𝓝 p)) := by
      apply comap_neBot
      intro W hw
      obtain ⟨_, ⟨hw', hk'⟩, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hp _ (inter_mem hw hk)
      exact ⟨⟨x, hx, hk'⟩, hw'⟩
    let F := comap e (𝓝 p)
    have ht : Tendsto e F (𝓝 p) := tendsto_comap
    have hr : RealConvergent F := by
      intro f
      obtain ⟨g, rfl⟩ := ContinuousMap.exists_restrict_eq hh f
      exact ⟨p g, tendsto_pi_nhds.mp ht g⟩
    obtain ⟨S, hs⟩ := large_fiber hb.powerset.powerset (exact_level ho inter_subset_left hne) hr
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    obtain ⟨v, h, h'⟩ := mem_sUnion.mp (hv.symm ▸ mem_univ x.val)
    have hm : v ∈ S := (show {w ∈ V | x.val ∈ w} = S from hx) ▸ And.intro h h'
    refine ⟨v, h, mem_closure_iff_nhds.mpr fun W hw ↦ ?_⟩
    obtain ⟨y, hy, hy'⟩ := Filter.nonempty_of_mem (inter_mem hs (ht hw))
    have he : {w ∈ V | y.val ∈ w} = S := hy
    exact ⟨_, hy', y.val, (show v ∈ {w ∈ V | y.val ∈ w} by rwa [he]).2, rfl⟩

/-- Finite multiplicity in one refinement gives a locally constant membership
pattern on a closed set approaching the prescribed evaluation limit. -/
theorem real_of_submeta (h : NormalSpace X ∧ T2Space X) [hs : SubmetacompactSpace X]
    [BelowMeasurable X] : RealcompactSpace X := by
  classical
  obtain ⟨hn, ht⟩ := h
  have : T4Space X := ⟨⟩
  refine ⟨⟨isEmbedding_realEvaluation, isClosed_of_closure_subset ?_⟩⟩
  intro p hp
  by_contra he
  let U := {u : Set X | IsOpen u ∧ p ∉ closure (realEvaluation '' u)}
  have hc : ⋃₀ U = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨u, v, hu, hv, hx, hy, hd⟩ := t2_separation
      (show realEvaluation x ≠ p from fun e ↦ he ⟨x, e⟩)
    refine ⟨_, ⟨hu.preimage continuous_realEvaluation, fun hh ↦ ?_⟩, hx⟩
    exact closure_minimal ((image_preimage_subset _ _).trans
      (show u ⊆ vᶜ from fun _ h ↦ disjoint_left.mp hd h)) hv.isClosed_compl hh hy
  obtain ⟨V, hv, hfin⟩ := hs.refineCover U (fun _ h ↦ h.1) hc
  obtain ⟨⟨n,k⟩, hnk⟩ := near_countable hp (fun i : ℕ × ℕ ↦ low (V i.1) i.2) (by
    intro x
    obtain ⟨n, h⟩ := hfin x
    exact ⟨(n, h.toFinset.card), fun s hs ↦ Finset.card_le_card
      (fun v hv ↦ h.mem_toFinset.mpr (hs v hv))⟩)
  obtain ⟨v, hv', hp'⟩ := near_member (hv n).isOpen (hv n).cover ⟨k, hnk⟩
  obtain ⟨u, hu, hs⟩ := (hv n).refines v hv'
  exact hu.2 (closure_mono (image_mono hs) hp')

end TopologyByExample.PiReal4

end
end _Consolidated_008

-- Source: TopologyByExample.Theorems.PiSeparation
section _Consolidated_009

/-!
# Inseparability, connectedness and partition spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Topology TopologicalSpace Set

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Any two distinguishable points would admit disjoint open neighbourhoods. -/
theorem indiscrete_of_r1_preirreducible [R1Space X] [PreirreducibleSpace X] :
    IndiscreteTopology X := by
  refine .of_forall_inseparable fun x y ↦ ?_
  by_contra h
  obtain ⟨u, v, hu, hv, hx, hy, hd⟩ := r1_separation h
  exact (not_disjoint_iff_nonempty_inter.mpr
    (nonempty_preirreducible_inter hu hv ⟨x, hx⟩ ⟨y, hy⟩)) hd

/-- In an R₀ space an isolated singleton is clopen. -/
theorem subsingleton_of_r0_isolated_preconnected [R0Space X] [HasIsolatedPoint X]
    [PreconnectedSpace X] : Subsingleton X := by
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  have hc : IsClosed ({x} : Set X) := by
    refine isClosed_of_closure_subset fun y hy ↦ ?_
    exact (specializes_iff_mem_closure.mpr hy).symm.mem_open hx (mem_singleton x)
  have he := IsClopen.eq_univ ⟨hc, hx⟩ (singleton_nonempty x)
  have eq (y : X) : y = x := mem_singleton_iff.mp (he.symm ▸ mem_univ y)
  exact ⟨fun a b ↦ (eq a).trans (eq b).symm⟩

/-- The blocks refine every open cover of a partition space. -/
theorem PartitionTopologySpace.ultraparacompact [PartitionTopologySpace X] :
    UltraparacompactSpace X := by
  have := regular (X := X)
  have := alexandrov (X := X)
  refine ⟨fun U hU hcov ↦ ⟨fun _ ↦ range (fun x : X ↦ closure {x}), fun _ ↦ ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change IsOpen (closure {x})
      rw [R0Space.closure_singleton, ← nhdsKer_singleton_eq_ker_nhds]
      exact isOpen_nhdsKer
    · exact eq_univ_of_forall fun x ↦ mem_sUnion.mpr
        ⟨closure {x}, ⟨x, rfl⟩, subset_closure (mem_singleton x)⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu, hx⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃₀ U)
      exact ⟨u, hu, closure_minimal (singleton_subset_iff.mpr hx) (closed _ (hU u hu))⟩
  · rintro x _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
    exact inseparable_iff_closure_eq.mp
      ((specializes_iff_mem_closure.mpr ha).inseparable.trans
        (specializes_iff_mem_closure.mpr hb).inseparable.symm)

end TopologyByExample

end
end _Consolidated_009

-- Source: TopologyByExample.Theorems.PiSmirnov
section _Consolidated_010

/-!
# Pseudometrization from paracompactness and local pseudometrics

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Smirnov

variable {X : Type*} [TopologicalSpace X]

private theorem lift_layer {K V : Set X} (hk : IsClosed K)
    {B : Set (Set K)} (hb : LocallyFinite (fun b : B ↦ (b : Set K))) (x : X) :
    ∃ t ∈ 𝓝 x, {b : B | ((V ∩ (Subtype.val '' (b : Set K))) ∩ t).Nonempty}.Finite := by
  by_cases hx : x ∈ K
  · obtain ⟨t, ht, hf⟩ := hb ⟨x, hx⟩
    obtain ⟨s, hs, hst⟩ := (mem_nhds_subtype K ⟨x, hx⟩ t).mp ht
    refine ⟨s, hs, hf.subset ?_⟩
    rintro b ⟨_, ⟨_, y, hy, rfl⟩, hz⟩
    exact ⟨y, hy, hst hz⟩
  · refine ⟨Kᶜ, hk.isOpen_compl.mem_nhds hx, Set.finite_empty.subset ?_⟩
    rintro b ⟨_, ⟨_, y, _, rfl⟩, hz⟩
    exact (hz y.property).elim

/-- A locally finite refinement lets the bases of the closed charts be combined by level. -/
theorem pseudo [LocallyPseudoMetrizableSpace X] [R1Space X] [ParacompactSpace X] :
    PseudoMetrizableSpace X := by
  classical
  have charts (x : X) : ∃ K ∈ 𝓝 x, IsClosed K ∧ SigmaLocallyFiniteBase K := by
    obtain ⟨S, hs, hm⟩ := LocallyPseudoMetrizableSpace.out x
    obtain ⟨K, hk, hc, hks⟩ := exists_mem_nhds_isClosed_subset hs
    have : PseudoMetrizableSpace K := (IsEmbedding.inclusion hks).isInducing.pseudoMetrizableSpace
    let := pseudoMetrizableSpacePseudoMetric K
    exact ⟨K, hk, hc, sigmaLocallyFiniteBase_of_pseudoMetricSpace⟩
  choose K hm hc hb using charts
  obtain ⟨V, ho, hcov, hv, hsub⟩ := precise_refinement (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) (iUnion_eq_univ_iff.mpr fun x ↦
      ⟨x, mem_interior_iff_mem_nhds.mpr (hm x)⟩)
  choose B hB hf using fun i ↦ (hb i).exists_basis
  let W (n : ℕ) (i : X) (b : B i n) := V i ∩ (Subtype.val '' (b : Set (K i)))
  let D (n : ℕ) := ⋃ i, range (W n i)
  suffices SigmaLocallyFiniteBase X from pseudoMetrizableSpace_of_sigmaLocallyFiniteBase
  refine ⟨⟨D, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ?_⟩⟩
  · intro U hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    obtain ⟨i, b, rfl⟩ := mem_iUnion.mp hn
    obtain ⟨s, hs, he⟩ := IsInducing.subtypeVal.isOpen_iff.mp
      ((hB i).isOpen (mem_iUnion.mpr ⟨n, b.property⟩))
    have eq : W n i b = V i ∩ s := by
      unfold W
      rw [← he, image_preimage_eq_inter_range, Subtype.range_val]
      exact Set.ext fun y ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩,
        fun h ↦ ⟨h.1, h.2, interior_subset (hsub i h.1)⟩⟩
    rw [eq]
    exact (ho i).inter hs
  · intro x U hx hu
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcov x
    let z : K i := ⟨x, interior_subset (hsub i hi)⟩
    obtain ⟨b, hb', hz, hbu⟩ := (hB i).exists_subset_of_mem_open
      (show z ∈ Subtype.val ⁻¹' U from hx) (hu.preimage continuous_subtypeVal)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb'
    refine ⟨W n i ⟨b, hn⟩, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, mem_range_self _⟩⟩,
      ⟨hi, z, hz, rfl⟩, ?_⟩
    rintro _ ⟨_, y, hy, rfl⟩
    exact hbu hy
  · intro n x
    obtain ⟨s, hs, hi⟩ := hv x
    choose t ht htf using fun i ↦ lift_layer (V := V i) (hc i) (hf i n) x
    refine ⟨s ∩ ⋂ i ∈ {i | (V i ∩ s).Nonempty}, t i,
      inter_mem hs ((biInter_mem hi).mpr fun i _ ↦ ht i), ?_⟩
    apply Set.Finite.of_finite_image (f := fun b : D n ↦ (b : Set X)) _
      Subtype.val_injective.injOn
    refine (hi.biUnion fun i _ ↦ (htf i).image (W n i)).subset ?_
    rintro _ ⟨b, ⟨y, hy, hys, hyt⟩, rfl⟩
    obtain ⟨i, a, ha⟩ := mem_iUnion.mp b.property
    change y ∈ (b : Set X) at hy
    change (b : Set X) ∈ _
    rw [← ha] at hy ⊢
    have his : (V i ∩ s).Nonempty := ⟨y, hy.1, hys⟩
    exact mem_iUnion₂.mpr ⟨i, his, a, ⟨y, hy, mem_iInter₂.mp hyt i his⟩, rfl⟩

end TopologyByExample.Smirnov

end
end _Consolidated_010
