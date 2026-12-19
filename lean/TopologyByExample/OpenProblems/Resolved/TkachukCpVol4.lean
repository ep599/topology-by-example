/-
Copyright (c) 2026 David R. MacIver, contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov, David R. MacIver, Deklan Webster, Lucas Wiman
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.LeftRightNhds
public import TopologyByExample.OpenProblems.Resolved.Helpers.GeneralLayer016
public import TopologyByExample.OpenProblems.Resolved.Helpers.TbeOp3216
public import TopologyByExample.OpenProblems.TkachukCpVol4
public import TopologyByExample.Theorems.BetaNatLEquivalence
public import TopologyByExample.Theorems.CompactHausdorffExamples
import TopologyByExample.Theorems.CpTransfers
import TopologyByExample.Theorems.TinyBundle011

/-!
# Consolidated module `TopologyByExample.OpenProblems.Resolved.TkachukCpVol4`

Consolidated from 33 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: CpFiniteImage/FiniteCoordinates.lean
section _Consolidated_001

/-!
# The finite-support part of the unit cube

This space is the union of its compact strata of bounded support size. It has no countable
network when there are uncountably many coordinates.

This file was written by Codex (OpenAI's GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.OpenProblems.Solutions.FiniteCoordinates

variable (D : Type)

/-- The subspace of points with finite support. -/
abbrev Y := {v : D → unitInterval // {i | v i ≠ 0}.Finite}

/-- The functions on which at most `n` coordinates satisfy the predicate `P`. -/
def atMost {Z : Type*} (P : Z → D → Prop) (n : ℕ) : Set Z :=
  {f | ∀ s : Finset D, n < s.card → ∃ i ∈ s, ¬P f i}

/-- Bounding the number of coordinates that satisfy an open condition gives a closed set. -/
theorem isClosed_atMost {Z : Type*} [TopologicalSpace Z] (P : Z → D → Prop)
    (h : ∀ i, IsOpen {f | P f i}) (n : ℕ) : IsClosed (atMost D P n) := by
  classical
  have heq : atMost D P n =
      ⋂ s : Finset D, ⋂ _ : n < s.card, ⋃ i ∈ s, {f : Z | ¬P f i} := by
    ext f
    simp only [atMost, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    s.finite_toSet.isClosed_biUnion fun i _ ↦ (h i).isClosed_compl

/-- A bound on the size of every finite subset of the support makes the support finite. -/
theorem finite_of_mem_atMost {Z : Type*} {P : Z → D → Prop} {z : Z} {n : ℕ}
    (hz : z ∈ atMost D P n) : {i | P z i}.Finite := by
  classical
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
  obtain ⟨i, hi, hp⟩ := hz s (by omega)
  exact hp (hs hi)

/-- The size of a finite support bounds the size of its subsets. -/
theorem mem_atMost_of_finite {Z : Type*} {P : Z → D → Prop} {z : Z}
    (hz : {i | P z i}.Finite) : ∃ n, z ∈ atMost D P n := by
  classical
  refine ⟨hz.toFinset.card, fun s h ↦ ?_⟩
  by_contra! hn
  exact h.not_ge (Finset.card_le_card fun i hi ↦ hz.mem_toFinset.mpr (hn i hi))

/-- The finite-support cube is a countable union of compact strata. -/
theorem sigmaCompact : SigmaCompactSpace (Y D) := by
  classical
  let P (f : D → unitInterval) (i : D) := f i ≠ 0
  have heq : {v : D → unitInterval | {i | v i ≠ 0}.Finite} = ⋃ n, atMost D P n := by
    ext f
    constructor
    · exact fun h ↦ mem_iUnion.mpr (mem_atMost_of_finite D (P := P) (z := f) h)
    · exact fun h ↦ let ⟨_, hn⟩ := mem_iUnion.mp h; finite_of_mem_atMost D hn
  apply isSigmaCompact_univ_iff.mp
  have hr : range (fun v : Y D ↦ v.val) = {v : D → unitInterval | {i | v i ≠ 0}.Finite} :=
    ext fun f ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.property, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  rw [Subtype.isSigmaCompact_iff, image_univ, hr, heq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (isClosed_atMost D P
    (fun i ↦ isOpen_ne_fun (continuous_apply i) continuous_const) n).isCompact

/-- Each countable choice of network representatives misses an entire coordinate. -/
theorem no_network [Uncountable D] : ¬ HasCountableNetwork (Y D) := by
  classical
  rintro ⟨N, hN, net⟩
  let point (S : Set (Y D)) : Y D := if h : S.Nonempty then h.choose else ⟨0, by simp⟩
  have memPoint {S : Set (Y D)} (h : S.Nonempty) : point S ∈ S := by
    simpa [point, h] using h.choose_spec
  have hc := hN.biUnion (fun S _ ↦ (point S).property.countable)
  obtain ⟨d, hd⟩ := nonempty_compl.mpr (fun he ↦ not_countable_univ (α := D) (he ▸ hc))
  let spike : Y D := ⟨fun x ↦ if x = d then 1 else 0,
    (finite_singleton d).subset (by intro x hx; by_contra hn; simp [hn] at hx)⟩
  let U : Set (Y D) := {z | z.val d ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun ((continuous_apply d).comp continuous_subtypeVal) continuous_const
  obtain ⟨S, hS, hs, hsub⟩ := net U hU spike (by simp [U, spike])
  exact hd (mem_biUnion hS (hsub (memPoint ⟨_, hs⟩)))

/-- A threshold that sends small differences exactly to zero. -/
def clip (r : ℝ) : unitInterval := ⟨min 1 (max 0 (r - 1)), by
  constructor
  · positivity
  · exact min_le_left _ _⟩

/-- Thresholding and clipping is continuous. -/
theorem continuous_clip : Continuous clip :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max
    (continuous_id.sub continuous_const))) _

/-- Values at most one disappear under the threshold. -/
theorem clip_zero {r : ℝ} (hr : r ≤ 1) : clip r = 0 := by
  apply Subtype.ext
  simp only [clip, max_eq_left (sub_nonpos.mpr hr), zero_le_one, inf_of_le_right, Icc.mk_zero,
      Icc.coe_zero]

/-- A unit-interval value can be prescribed by adding one before thresholding. -/
theorem clip_shift (y : unitInterval) : clip ((y : ℝ) + 1) = y := by
  apply Subtype.ext
  simp only [clip, add_sub_cancel_right, max_eq_right y.property.1, min_eq_right y.property.2,
      Subtype.coe_eta]

end TopologyByExample.OpenProblems.Solutions.FiniteCoordinates

end
end _Consolidated_001

-- Source: DiscreteCpStability.lean
section _Consolidated_002

/-!
# Stability of the discrete natural numbers

The pointwise function space on ℕ is Baire. On ℕ × OnePoint ℕ, bounding the values on
one compact slice gives meagreness by finite interpolation. This distinguishes the two
function spaces.
On the other hand, adjoining a subspace to ℕ by disjoint union preserves its homeomorphism type.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

open Set Filter Function Topology TopologicalSpace
open TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.TkachukCpVol4

namespace TopologyByExample.OpenProblems.Solutions.DiscreteCpStability
private abbrev Y := ℕ × OnePoint ℕ

open PointwiseFunctionSpace

/-- The discrete natural numbers fail S-stability. -/
public theorem nat_not_sStable : ¬ IsSStable ℕ := by
  rintro ⟨e, _, _⟩
  have : BaireSpace (PointwiseFunctionSpace ℕ ℝ) :=
    discreteHomeomorph.isOpenEmbedding.baireSpace
  have : BaireSpace (PointwiseFunctionSpace Y ℝ) :=
    ((homeomorphSubtype.trans e.symm).trans homeomorphSubtype.symm).isOpenEmbedding.baireSpace
  have : Nonempty (PointwiseFunctionSpace Y ℝ) := ⟨⟨ContinuousMap.const Y 0⟩⟩
  rcases anticompact_or_pseudocompact (X := Y) (Y := ℝ) inferInstance inferInstance
      inferInstance (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) with h | h
  · let i : OnePoint ℕ → Y := fun x ↦ (0, x)
    have hi : Continuous i := continuous_const.prodMk continuous_id
    have hfin := h.finite_of_isCompact _ (isCompact_range hi)
    exact infinite_range_of_injective (show Injective i from fun _ _ he ↦ congrArg Prod.snd he) hfin
  · obtain ⟨⟨b, hb⟩, -⟩ := h.bddAbove_and_bddBelow_range ⟨id, continuous_id⟩
    exact (not_le.mpr (lt_add_one b)) (hb ⟨b + 1, rfl⟩)

/-- The discrete natural numbers refute the metrizable assertion of TBE-OP-1114. -/
public theorem op1114 : ¬ InfiniteMetrizableIsSStable :=
  fun h ↦ nat_not_sStable (h ℕ inferInstance inferInstance inferInstance)

/-- Adjoining any closed subspace to the discrete natural numbers preserves linear equivalence. -/
public theorem nat_lStable : IsLStable ℕ := by
  intro A _
  obtain ⟨e⟩ : Nonempty ((ℕ ⊕ A) ≃ ℕ) := nonempty_equiv_of_countable
  let h : CpSpace ℕ ≃ₜ CpSpace (ℕ ⊕ A) :=
    { toFun := fun f ↦ ⟨f.val ∘ e, continuous_of_discreteTopology⟩
      invFun := fun g ↦ ⟨g.val ∘ e.symm, continuous_of_discreteTopology⟩
      left_inv := fun f ↦ by apply Subtype.ext; funext x; simp only [comp_apply,
          Equiv.apply_symm_apply]
      right_inv := fun g ↦ by apply Subtype.ext; funext x; simp only [comp_apply,
          Equiv.symm_apply_apply]
      continuous_toFun := (continuous_pi fun x ↦
        (continuous_apply (A := fun _ : ℕ ↦ ℝ) (e x)).comp
          (show Continuous (fun f : CpSpace ℕ ↦ f.val) from continuous_subtypeVal)).subtype_mk _
      continuous_invFun := (continuous_pi fun x ↦
        (continuous_apply (A := fun _ : ℕ ⊕ A ↦ ℝ) (e.symm x)).comp
          (show Continuous (fun g : CpSpace (ℕ ⊕ A) ↦ g.val) from
            continuous_subtypeVal)).subtype_mk _ }
  exact ⟨h, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The discrete natural numbers refute the general assertion of TBE-OP-3545. -/
public theorem op3545 : ¬ InfiniteLStableIsSStable :=
  fun h ↦ nat_not_sStable (h ℕ inferInstance inferInstance nat_lStable)

end TopologyByExample.OpenProblems.Solutions.DiscreteCpStability

end _Consolidated_002

-- Source: OkunevImage/Cardinals.lean
section _Consolidated_003

/-!
# Comparing the cardinal invariants of the two spaces

Every subspace of the double arrow is separable. Project it onto the unit interval and
choose countable subsets approximating each projected point from the left and from the
right, respectively. Above these two countable sets take all points in the subspace.
The order neighborhoods of lower and upper arrow points show that this countable set
is dense. The double arrow is also hereditarily Lindelöf. Both properties pass to
countable topological sums. Consequently the sum has countable spread, hereditary
density, and hereditary Lindelöf degree.

In the one-point compactification of an uncountable discrete space, the original
discrete space is a subspace whose density, Lindelöf degree and cardinality coincide.

This file was written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public section

noncomputable section
open Topology TopologicalSpace Set Cardinal Function
open scoped Cardinal
namespace TopologyByExample.OpenProblems.Solutions.OkunevInvariants
open DoubleArrow
/-- Countably many disjoint copies of the double arrow. -/
abbrev X := ℕ × DoubleArrow
/-- The cardinality of the unit interval, with discrete topology. -/
abbrev D := WithDiscreteTopology unitInterval
/-- The one-point compactification of the discrete space. -/
abbrev Y := _root_.OnePoint D

private theorem arrow_dense (S : Set DoubleArrow) :
    ∃ d ⊆ S, d.Countable ∧ S ⊆ closure d := by
  classical
  let E := proj '' S
  obtain ⟨l, hl, hcl, hLl⟩ := exists_countable_subset_mem_closure_inter_Iic E
  obtain ⟨r, hr, hcr, hLr⟩ := exists_countable_subset_mem_closure_inter_Ici E
  let d := S ∩ proj ⁻¹' (l ∪ r)
  refine ⟨d, inter_subset_left, (countable_proj_preimage (hcl.union hcr)).mono inter_subset_right,
    fun p hp => mem_closure_iff.mpr fun U hU hpU => ?_⟩
  induction p using DoubleArrow.induction with
  | lower x hx =>
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hpU)
      ⟨upper 0 zero_lt_one, by simpa only [upper_lt_lower] using hx⟩
    have hax : proj a < x := by induction a using DoubleArrow.induction <;> simpa using ha
    obtain ⟨z, hz, hzl, hzx⟩ := mem_closure_iff.mp (hLl x ⟨_, hp, rfl⟩) _
      isOpen_Ioi hax
    rcases (show z ≤ x from hzx).lt_or_eq with h | rfl
    · obtain ⟨b, hb, hzb⟩ := hl hzl
      have hab : a < b := lt_of_proj_lt (hzb ▸ hz)
      have hbu : b < lower x hx := lt_of_proj_lt (by simpa only [hzb, proj_lower] using h)
      exact ⟨b, hsub ⟨hab, hbu.le⟩, hb, Or.inl (hzb.symm ▸ hzl)⟩
    · exact ⟨_, hpU, hp, Or.inl hzl⟩
  | upper x hx =>
    obtain ⟨a, ha, hsub⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hpU)
      ⟨lower 1 zero_lt_one, by simpa only [upper_lt_lower] using hx⟩
    have hax : x < proj a := by induction a using DoubleArrow.induction <;> simpa using ha
    obtain ⟨z, hz, hzr, hzx⟩ := mem_closure_iff.mp (hLr x ⟨_, hp, rfl⟩) _
      isOpen_Iio hax
    rcases (show x ≤ z from hzx).lt_or_eq with h | rfl
    · obtain ⟨b, hb, hzb⟩ := hr hzr
      have hba : b < a := lt_of_proj_lt (hzb ▸ hz)
      have hbu : upper x hx < b := lt_of_proj_lt (by simpa only [proj_upper, hzb] using h)
      exact ⟨b, hsub ⟨hbu.le, hba⟩, hb, Or.inr (hzb.symm ▸ hzr)⟩
    · exact ⟨_, hpU, hp, Or.inr hzr⟩

private def slice (s : Set X) (n : ℕ) : Set DoubleArrow := {x | (n, x) ∈ s}
private theorem slices (s : Set X) : (⋃ n, Prod.mk n '' slice s n) = s := by
  ext p
  constructor
  · rintro h
    obtain ⟨_, _, hi, rfl⟩ := mem_iUnion.mp h
    exact hi
  · intro h
    exact mem_iUnion.mpr ⟨_, _, h, rfl⟩

private theorem row_cont (n : ℕ) : Continuous (Prod.mk n : DoubleArrow → X) :=
  continuous_const.prodMk continuous_id

private theorem sub_sep (s : Set X) : SeparableSpace s := by
  classical
  choose d hds hc hd using fun n => arrow_dense (slice s n)
  let a := ⋃ n, Prod.mk n '' d n
  have has : a ⊆ s := by
    intro x hx
    obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact hds n hy
  have hac : a.Countable := countable_iUnion fun n => (hc n).image _
  have hcl : s ⊆ closure a := by
    rintro ⟨n, x⟩ hx
    have h := image_closure_subset_closure_image (row_cont n) (s := d n)
    exact closure_mono (subset_iUnion (fun n => Prod.mk n '' d n) n)
      (h ⟨x, hd n hx, rfl⟩)
  refine ⟨(Subtype.val ⁻¹' a), hac.preimage Subtype.val_injective, ?_⟩
  rw [Subtype.dense_iff, image_preimage_eq_of_subset]
  · exact hcl
  · simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using has

private theorem sub_lind (s : Set X) : LindelofSpace s := by
  apply isLindelof_iff_lindelofSpace.mp
  rw [← slices s]
  exact isLindelof_iUnion fun n => (IsLindelof.of_coe (s := slice s n)).image (row_cont n)

private theorem spread_small : topSpread X ≤ ℵ₀ := by
  apply csSup_le'
  rintro _ ⟨s, hsd, rfl⟩
  exact mk_le_aleph0_iff.mpr ((isLindelof_iff_lindelofSpace.mpr (sub_lind s)).countable
    (isDiscrete_iff_discreteTopology.mp hsd)).to_subtype

private theorem hd_small : topHereditaryDensity X ≤ ℵ₀ := by
  apply ciSup_le
  intro s
  let := sub_sep s
  obtain ⟨d, hc, hd⟩ := exists_countable_dense s
  exact (csInf_le' (s := {κ | ∃ d : Set s, Dense d ∧ #d = κ}) ⟨d, hd, rfl⟩).trans
    (mk_le_aleph0_iff.mpr hc.to_subtype)

private theorem hl_small : topHereditaryLindelof X ≤ ℵ₀ := by
  apply ciSup_le
  intro s
  apply csInf_le'
  intro U ho hcov
  have hcover : (univ : Set s) ⊆ ⋃ u : U, (u : Set s) := by
    rw [iUnion_subtype, sUnion_eq_biUnion] at *
    exact le_of_eq hcov.symm
  obtain ⟨e, hc, he⟩ := (isLindelof_univ_iff.mpr (sub_lind s)).elim_countable_subcover
    (fun u : U => (u : Set s)) (fun u => ho _ u.property) hcover
  refine ⟨Subtype.val '' e, fun _ ⟨u, _, h⟩ => h ▸ u.property,
    mk_le_aleph0_iff.mpr (hc.image _).to_subtype, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨u, hue, hxu⟩ := mem_iUnion₂.mp (he (mem_univ x))
  exact mem_sUnion.mpr ⟨_, mem_image_of_mem _ hue, hxu⟩

private abbrev points : Set Y := range (_root_.OnePoint.some : D → Y)
private def pointEquiv : D ≃ₜ points :=
  _root_.OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
private instance : DiscreteTopology points := pointEquiv.discreteTopology
private theorem big_points : ¬ #points ≤ ℵ₀ := by
  rw [← mk_congr pointEquiv.toEquiv]
  rw [mk_congr (WithTopology.equiv unitInterval ⊥)]
  rw [mk_Icc_real zero_lt_one]
  exact aleph0_lt_continuum.not_ge

private theorem spread_big : #points ≤ topSpread Y := by
  unfold topSpread
  apply le_csSup
  · exact ⟨#Y, fun _ ⟨s, _, he⟩ => he ▸ mk_set_le s⟩
  · exact ⟨points, isDiscrete_iff_discreteTopology.mpr inferInstance, rfl⟩

private theorem hd_big : #points ≤ topHereditaryDensity Y := by
  refine le_trans ?_ (le_ciSup (f := fun s : Set Y => topDensity s) bddAbove_of_small points)
  apply le_csInf
  · exact ⟨_, univ, dense_univ, rfl⟩
  rintro κ ⟨s, hd, rfl⟩
  have he : s = Set.univ := (isClosed_discrete s).closure_eq.symm.trans hd.closure_eq
  simp only [he, mk_univ, Std.le_refl]

private theorem hl_big : #points ≤ topHereditaryLindelof Y := by
  refine le_trans ?_ (le_ciSup (f := fun s : Set Y => topLindelofDegree s) bddAbove_of_small points)
  apply le_csInf
  · exact ⟨#(Set points), fun u _ hu => ⟨u, subset_rfl, mk_set_le u, hu⟩⟩
  intro κ hk
  let u : Set (Set points) := range fun x : points => {x}
  have hu : ⋃₀ u = Set.univ := eq_univ_of_forall fun x =>
    mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩
  obtain ⟨v, hv, hvκ, he⟩ := hk u (fun _ _ => isOpen_discrete _) hu
  have hmem (x : points) : {x} ∈ v := by
    obtain ⟨w, hw, hx⟩ := mem_sUnion.mp (he ▸ mem_univ x)
    obtain ⟨y, rfl⟩ := hv hw
    exact mem_singleton_iff.mp hx ▸ hw
  let f (x : points) : v := ⟨{x}, hmem x⟩
  exact (mk_le_of_injective (f := f) fun x y h =>
    singleton_injective (Subtype.ext_iff.mp h)).trans hvκ

/-- The compactification has strictly larger spread than the sum. -/
theorem not_mono_spread : ¬ max ℵ₀ (topSpread Y) ≤ max ℵ₀ (topSpread X) :=
  fun h => big_points (spread_big.trans
    ((le_max_right ..).trans (h.trans (max_le le_rfl spread_small))))

/-- The compactification has strictly larger hereditary density than the sum. -/
theorem not_mono_hd : ¬ max ℵ₀ (topHereditaryDensity Y) ≤ max ℵ₀ (topHereditaryDensity X) :=
  fun h => big_points (hd_big.trans ((le_max_right ..).trans (h.trans (max_le le_rfl hd_small))))

/-- The compactification has strictly larger hereditary Lindelöf degree than the sum. -/
theorem not_mono_hl : ¬ max ℵ₀ (topHereditaryLindelof Y) ≤ max ℵ₀ (topHereditaryLindelof X) :=
  fun h => big_points (hl_big.trans ((le_max_right ..).trans (h.trans (max_le le_rfl hl_small))))

end TopologyByExample.OpenProblems.Solutions.OkunevInvariants

end
end
end _Consolidated_003

-- Source: TbeOp0446.lean
section _Consolidated_004

/-!
# `βℕ` is not `l`-equivalent to a compactum with a convergent sequence

Open Problem 4.4.12 of Tkachuk's *A `C_p`-Theory Problem Book*, Volume 4 (as catalogued) asks
whether every infinite compact Hausdorff space is `l`-equivalent to a compact Hausdorff space
containing a nontrivial convergent sequence. The space `βℕ` is not: this is
`TopologyByExample.CpLinear.not_lEquivalent_betaNat`, which this file applies to the catalogue
statement.

This file was written by Claude Fable 5.2 (Anthropic's AI model) working under the direction of
Deklan Webster.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0446

open TopologyByExample.OpenProblems.TkachukCpVol4

/-- **TBE-OP-0446** (Tkachuk, *A `C_p`-Theory Problem Book* Vol. 4, Open Problem 4.4.12, as
catalogued): not every infinite compact Hausdorff space is `l`-equivalent to a compact Hausdorff
space containing a nontrivial convergent sequence. The space `βℕ` is a counterexample. -/
theorem not_compactLEquivToCompactWithConvergentSeq :
    ¬ CompactLEquivToCompactWithConvergentSeq := by
  intro H
  have : Infinite (Ultrafilter ℕ) := Infinite.of_injective _ Ultrafilter.pure_injective
  obtain ⟨Y, _, -, _, _, hseq, hl⟩ :=
    H (Ultrafilter ℕ) inferInstance inferInstance inferInstance inferInstance
  exact CpLinear.not_lEquivalent_betaNat hseq hl

end TopologyByExample.OpenProblems.Solutions.TbeOp0446

end
end _Consolidated_004

-- Source: TbeOp0449/Base.lean
section _Consolidated_005

/-!
# Two graphs over the interval

Each sheet will carry the topology induced by one of the two graph maps.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

/-- The set of labels and heights. -/
abbrev R := unitInterval

/-- The ambient space of both graphs. -/
abbrev Z := R × R

/-- The point on the indicated graph at a fixed label. -/
def atGraph (d : Bool → R → R) (b : Bool) (r : R) : Z := (r, d b r)

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_005

-- Source: TbeOp0644/Blocks.lean
section _Consolidated_006

/-!
# A space with growing square blocks and an optional convergent sequence

At the distinguished point, a neighborhood omits at most a bounded number of points
from each sufficiently late block, and only finitely many points of the extra summand.
The minimum of the row maxima of a continuous function converges to its value at the
distinguished point.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section
noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0644

open Filter Set Topology OpenProblems OpenProblems.TkachukCpVol4


/-- The square at stage `n`. -/
abbrev Grid (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Take `B` empty for the first example and countably infinite for the second. -/
inductive Pt (B : Type)
  | tip
  | cell (n : ℕ) (q : Grid n)
  | extra (b : B)

open Pt

variable {B : Type}

/-- A neighborhood has eventually uniformly bounded omissions. -/
def IsLarge (s : Set (Pt B)) : Prop :=
  (∃ M : ℕ, ∀ᶠ n in atTop, ∃ F : Finset (Grid n), F.card ≤ M ∧
    ∀ q ∉ F, cell n q ∈ s) ∧ (∀ᶠ b in cofinite, extra b ∈ s)

theorem IsLarge.mono {s t : Set (Pt B)} (hs : IsLarge s) (hst : s ⊆ t) : IsLarge t := by
  obtain ⟨⟨M, hM⟩, he⟩ := hs
  refine ⟨⟨M, ?_⟩, he.mono fun _ h => hst h⟩
  filter_upwards [hM] with n hn
  obtain ⟨F, hF, hf⟩ := hn
  exact ⟨F, hF, fun q h => hst (hf q h)⟩

theorem IsLarge.inter {s t : Set (Pt B)} (hs : IsLarge s) (ht : IsLarge t) :
    IsLarge (s ∩ t) := by
  obtain ⟨⟨M, hM⟩, hm⟩ := hs
  obtain ⟨⟨N, hN⟩, hn⟩ := ht
  refine ⟨⟨M + N, ?_⟩, hm.and hn⟩
  filter_upwards [hM, hN] with n h h'
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := h'
  refine ⟨F ∪ G, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hG), ?_⟩
  intro q hq
  simp only [Finset.mem_union, not_or] at hq
  exact ⟨hf _ hq.1, hg _ hq.2⟩

instance : TopologicalSpace (Pt B) where
  IsOpen s := tip ∈ s → IsLarge s
  isOpen_univ _ :=
    ⟨⟨0, Eventually.of_forall fun _ => ⟨∅, le_rfl, fun _ _ => trivial⟩⟩,
      Eventually.of_forall fun _ => trivial⟩
  isOpen_inter _ _ hs ht h := IsLarge.inter (hs h.1) (ht h.2)
  isOpen_sUnion S hs h := by
    obtain ⟨s, hsS, hx⟩ := h
    exact (hs s hsS hx).mono (subset_sUnion_of_mem hsS)

theorem pt_open {s : Set (Pt B)} : IsOpen s ↔ (tip ∈ s → IsLarge s) := Iff.rfl

theorem isolated {x : Pt B} (hx : x ≠ tip) : IsOpen ({x} : Set (Pt B)) :=
  pt_open.mpr fun h => False.elim (hx (Eq.symm h))

instance : T1Space (Pt B) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  apply pt_open.mpr
  intro _
  constructor
  · refine ⟨0, ?_⟩
    cases x with
    | cell k q =>
      filter_upwards [eventually_gt_atTop k] with n hn
      exact ⟨∅, le_rfl, fun _ _ => by simp [hn.ne']⟩
    | _ => exact Eventually.of_forall fun _ => ⟨∅, le_rfl, fun _ _ => by simp⟩
  · apply eventually_cofinite.mpr
    cases x <;> simp

instance : CompletelyRegularSpace (Pt B) := by
  constructor
  intro x K hK hx
  have h : ∃ A : Set (Pt B), IsClopen A ∧ x ∉ A ∧ K ⊆ A := by
    by_cases he : x = tip
    · exact ⟨K, ⟨hK, pt_open.mpr fun hm => False.elim (hx (he ▸ hm))⟩, hx, Subset.rfl⟩
    · refine ⟨{x}ᶜ, (show IsClopen {x} from ⟨isClosed_singleton, isolated he⟩).compl,
        by simp only [mem_compl_iff, mem_singleton_iff, not_true_eq_false, not_false_eq_true], ?_⟩
      rintro _ hy rfl
      exact hx hy
  obtain ⟨A, hA, ha, hsub⟩ := h
  exact ⟨A.indicator (fun _ => 1), hA.continuous_indicator continuous_const,
    indicator_of_notMem ha _, fun _ hy => indicator_of_mem (hsub hy) _⟩

instance : T35Space (Pt B) := ⟨⟩

/-- Aggregate a block by the least of the row maxima. -/
def score (f : Pt B → ℝ) (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) =>
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) => f (cell n (i,j))

theorem continuous_score (n : ℕ) : Continuous (fun f : Pt B → ℝ => score f n) := by
  unfold score
  apply Continuous.finset_inf'_apply
  intro i _
  apply Continuous.finset_sup'_apply
  intro j _
  exact continuous_apply _

theorem score_add {D : Type} (f : Pt B → ℝ) (g : Pt D → ℝ) (n : ℕ) (r : ℝ)
    (h : ∀ q, g (cell n q) = f (cell n q) + r) : score g n = score f n + r := by
  unfold score
  simp only [h, ← Finset.sup'_add]
  exact (map_finset_inf' (OrderIso.addRight r) _ _).symm

private theorem free_line {n : ℕ} {F : Finset (Grid n)} (hF : F.card ≤ n)
    (p : Grid n → Fin (n + 1)) : ∃ i, ∀ q ∈ F, p q ≠ i := by
  have h : (F.image p).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans hF)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨i, fun q hq he => hi (Finset.mem_image.mpr ⟨q, hq, he⟩)⟩

/-- One full row and one full column suffice to control the aggregate from both sides. -/
theorem score_tendsto {f : Pt B → ℝ} (hf : Continuous f) :
    Tendsto (score f) atTop (𝓝 (f tip)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨M, hM⟩ := (pt_open.mp (isOpen_Ioi.preimage hf) ha).1
    filter_upwards [hM, eventually_ge_atTop M] with n hn hMn
    obtain ⟨F, hF, h⟩ := hn
    obtain ⟨j, hj⟩ := free_line (hF.trans hMn) Prod.snd
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    apply (Finset.lt_sup'_iff _).mpr
    exact ⟨j, Finset.mem_univ _, h (i,j) (fun hi => hj _ hi rfl)⟩
  · intro a ha
    obtain ⟨M, hM⟩ := (pt_open.mp (isOpen_Iio.preimage hf) ha).1
    filter_upwards [hM, eventually_ge_atTop M] with n hn hMn
    obtain ⟨F, hF, h⟩ := hn
    obtain ⟨i, hi⟩ := free_line (hF.trans hMn) Prod.fst
    apply (Finset.inf'_lt_iff _).mpr
    refine ⟨i, Finset.mem_univ _, (Finset.sup'_lt_iff _).mpr ?_⟩
    exact fun j _ => h (i,j) (fun hj => hi _ hj rfl)

/-- Continuity at the only possible nonisolated point gives convergence on the
extra summand along the cofinite filter. -/
theorem extra_tendsto {f : Pt B → ℝ} (hf : Continuous f) :
    Tendsto (fun b => f (extra b)) cofinite (𝓝 (f tip)) := by
  intro U hU
  obtain ⟨V, hVU, hV, hv⟩ := mem_nhds_iff.mp hU
  exact ((pt_open.mp (hV.preimage hf) hv).2).mono fun _ h => hVU h

private def dataSeq (f : Pt B → ℝ) : ℕ ⊕ B → ℝ
  | .inl n => score f n
  | .inr b => f (extra b)

private theorem dataSeq_tendsto {f : Pt B → ℝ} (hf : Continuous f) :
    Tendsto (dataSeq f) cofinite (𝓝 (f tip)) := by
  have hs := score_tendsto hf
  rw [← Nat.cofinite_eq_atTop] at hs
  rw [tendsto_def]
  intro s h
  have h₁ := (mem_cofinite.mp (hs h)).image (Sum.inl : ℕ → ℕ ⊕ B)
  have h₂ := (mem_cofinite.mp (extra_tendsto hf h)).image (Sum.inr : B → ℕ ⊕ B)
  apply mem_cofinite.mpr
  apply (h₁.union h₂).subset
  rintro (n | b) hx
  · exact Or.inl ⟨n, hx, rfl⟩
  · exact Or.inr ⟨b, hx, rfl⟩

variable {D : Type}

private def move (e : ℕ ⊕ D ≃ ℕ ⊕ B) (f : Pt B → ℝ) : Pt D → ℝ
  | tip => f tip
  | cell n q => f (cell n q) + (dataSeq f (e (.inl n)) - score f n)
  | extra b => dataSeq f (e (.inr b))

private theorem move_data (e : ℕ ⊕ D ≃ ℕ ⊕ B) (f : Pt B → ℝ) (i : ℕ ⊕ D) :
    dataSeq (move e f) i = dataSeq f (e i) := by
  cases i with
  | inr => rfl
  | inl n =>
    exact (score_add f (move e f) n (dataSeq f (e (.inl n)) - score f n)
      (fun _ => rfl)).trans (add_sub_cancel _ _)

private theorem move_cancel (e : ℕ ⊕ D ≃ ℕ ⊕ B) (f : Pt B → ℝ) :
    move e.symm (move e f) = f := by
  funext x
  cases x with
  | tip => rfl
  | extra b =>
    change dataSeq (move e f) (e.symm (.inr b)) = _
    rw [move_data, e.apply_symm_apply]
    rfl
  | cell n q =>
    have h : score (move e f) n = dataSeq f (e (.inl n)) := move_data e f (.inl n)
    simp only [move, h, move_data, e.apply_symm_apply]
    rw [show dataSeq f (.inl n) = score f n from rfl]
    ring

private theorem continuous_move (e : ℕ ⊕ D ≃ ℕ ⊕ B) : Continuous (move e) := by
  have hd (i : ℕ ⊕ B) : Continuous (fun f : Pt B → ℝ => dataSeq f i) := by
    cases i with
    | inl n => exact continuous_score n
    | inr b => exact continuous_apply _
  apply continuous_pi
  rintro (_ | ⟨n,q⟩ | b)
  · exact continuous_apply _
  · exact (continuous_apply _).add ((hd _).sub (continuous_score _))
  · exact hd _

private theorem move_preserves (e : ℕ ⊕ D ≃ ℕ ⊕ B) {f : Pt B → ℝ} (hf : Continuous f) :
    Continuous (move e f) := by
  have ht := (dataSeq_tendsto hf).comp e.injective.tendsto_cofinite
  have he : Tendsto (fun b => dataSeq f (e (.inr b))) cofinite (𝓝 (f tip)) :=
    ht.comp Sum.inr_injective.tendsto_cofinite
  have h₁ : Tendsto (fun n => dataSeq f (e (.inl n))) atTop (𝓝 (f tip)) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ht.comp Sum.inl_injective.tendsto_cofinite
  let g : Pt D → ℝ
    | tip => f tip
    | cell n q => f (cell n q)
    | extra b => dataSeq f (e (.inr b))
  let u (n : ℕ) := dataSeq f (e (.inl n)) - score f n
  let r : Pt D → ℝ
    | cell n _ => u n
    | _ => 0
  have hg : Continuous g := by
    refine continuous_def.mpr fun s hs => pt_open.mpr fun hx => ?_
    exact ⟨(pt_open.mp (hs.preimage hf) hx).1, he (hs.mem_nhds hx)⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [sub_self] using h₁.sub (score_tendsto hf)
  have hr : Continuous r := by
    refine continuous_def.mpr fun s hs => pt_open.mpr fun hx =>
      ⟨⟨0, ?_⟩, Eventually.of_forall fun _ => hx⟩
    filter_upwards [hu (hs.mem_nhds (show 0 ∈ s from hx))] with n hn
    exact ⟨∅, le_rfl, fun _ _ => hn⟩
  have h : move e f = fun x => g x + r x := by
    funext x
    cases x <;> simp [move, g, r, u]
  rw [h]
  exact hg.add hr

/-- Permutation of all aggregate and extra coordinates in the ambient real product. -/
private def moveHomeo (e : ℕ ⊕ D ≃ ℕ ⊕ B) : (Pt B → ℝ) ≃ₜ (Pt D → ℝ) where
  toFun := move e
  invFun := move e.symm
  left_inv := move_cancel e
  right_inv := move_cancel e.symm
  continuous_toFun := continuous_move e
  continuous_invFun := continuous_move e.symm

/-- The pointwise function spaces are homeomorphic. -/
theorem cp_equivalent : AreTEquivalent (Pt Empty) (Pt ℕ) := by
  let e := Equiv.natSumNatEquivNat.trans (Equiv.sumEmpty ℕ Empty).symm
  refine ⟨(moveHomeo e).subtype (p := Continuous) (q := Continuous) ?_⟩
  intro f
  refine ⟨move_preserves e, fun h => ?_⟩
  have h' : Continuous (move e.symm (move e f)) := move_preserves e.symm h
  rwa [move_cancel] at h'

end TopologyByExample.OpenProblems.Solutions.TbeOp0644

end
end
end _Consolidated_006

-- Source: TbeOp0646/Rigid.lean
section _Consolidated_007

/-!
# A compactum with no local embedding into a disjoint set

Given a sequence of pairwise incomparable connected compacta, add an isolated
blank to each and take a closed subspace of their product. Each nonblank
coordinate prescribes all preceding coordinates. The prescriptions repeat
dense subsets of all previous pieces arbitrarily late. Thus every nonempty
open set contains a whole piece. A connected subset varying at one coordinate
has to lie in the corresponding piece.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section
noncomputable section

open Set Function Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Op0646
namespace Pieces

variable (G : ℕ → Type)

/-- Each coordinate is either blank or a point in the corresponding piece. -/
abbrev Product := ∀ n, Unit ⊕ G n

/-- Take the prefix prescribed at index `n`, insert a point, and leave the tail blank. -/
def insertPoint (n : ℕ) (p : Product G) (x : G n) : Product G :=
  update (fun i ↦ if i < n then p i else Sum.inl ()) n (Sum.inr x)

theorem insertPoint_of_lt {n i : ℕ} (p : Product G) (x : G n) (hi : i < n) :
    insertPoint G n p x i = p i := by
  simp only [insertPoint, update_of_ne hi.ne, hi, ↓reduceIte]

theorem insertPoint_of_gt {n i : ℕ} (p : Product G) (x : G n) (hi : n < i) :
    insertPoint G n p x i = Sum.inl () := by
  simp only [insertPoint, update_of_ne hi.ne', hi.not_gt, ↓reduceIte]

@[simp] theorem insertPoint_same (n : ℕ) (p : Product G) (x : G n) :
    insertPoint G n p x n = Sum.inr x := by simp only [insertPoint, update_self]

variable [∀ n, TopologicalSpace (G n)] [∀ n, CompactSpace (G n)] [∀ n, MetrizableSpace (G n)]
  [∀ n, ConnectedSpace (G n)]

/-- Densely sample one piece using the second entry as the sample index. -/
def sample (a : ℕ × ℕ) := denseSeq (G a.1) a.2

/-- Code a blank prescription by zero and a previous piece and a dense point
by a positive integer. The second coordinate of the outer pair allows repetition. -/
def anchor (n : ℕ) : Product G :=
  match _h : n.unpair.1 with
  | 0 => fun _ ↦ Sum.inl ()
  | k + 1 => insertPoint G k.unpair.1 (anchor k.unpair.1) (sample G k.unpair)
termination_by n
decreasing_by
  have h₁ : n.unpair.1 ≤ n := Nat.unpair_left_le n
  have h₂ : k.unpair.1 ≤ k := Nat.unpair_left_le k
  omega

/-- The points compatible with all the prescribed prefixes. -/
def space : Set (Product G) :=
  {p | ∀ n, p n = Sum.inl () ∨ ∀ i < n, p i = anchor G n i}

theorem isClosed_space : IsClosed (space G) := by
  simp only [space, ofPred_forall, ofPred_or]
  refine isClosed_iInter fun n ↦ IsClosed.union
    (isClosed_eq (continuous_apply n) continuous_const) ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

theorem insert_mem (n : ℕ) {p : Product G} (hp : p ∈ space G)
    (he : ∀ i < n, p i = anchor G n i) (x : G n) :
    insertPoint G n p x ∈ space G := by
  intro i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [insertPoint_of_lt G p x h]
    exact (hp i).imp_right fun hi j hj ↦ (insertPoint_of_lt G p x (hj.trans h)).trans (hi j hj)
  · exact Or.inr fun j hj ↦ (insertPoint_of_lt G p x hj).trans (he j hj)
  · exact Or.inl (insertPoint_of_gt G p x h)

theorem prefix_mem (n : ℕ) : anchor G n ∈ space G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [anchor]
    split
    · exact fun _ ↦ Or.inl rfl
    · rename_i k e
      have h₁ := Nat.unpair_left_le n
      have h₂ := Nat.unpair_left_le k
      exact insert_mem G _ (ih _ (show k.unpair.1 < n by omega)) (fun _ _ ↦ rfl) _

/-- The entire nth piece, with the prefix attached. -/
def sheet (n : ℕ) (x : G n) : space G :=
  ⟨insertPoint G n (anchor G n) x, insert_mem G n (prefix_mem G n) (fun _ _ ↦ rfl) x⟩

theorem sheet_injective (n : ℕ) : Injective (sheet G n) := by
  intro x y h
  have := congrArg (fun p : space G ↦ p.val n) h
  simpa only [sheet, insertPoint_same, Sum.inr.injEq] using this

theorem continuous_sheet (n : ℕ) : Continuous (sheet G n) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = n
  · subst i
    simpa only [insertPoint_same] using (continuous_inr : Continuous (Sum.inr : G n → Unit ⊕ G n))
  · simp only [insertPoint, update_of_ne hi]
    exact continuous_const

/-- Approximate any compatible prefix with one prescribed at a later stage. -/
theorem approx (p : space G) (I : Finset ℕ) (V : ∀ i, Set (Unit ⊕ G i))
    (hV : ∀ i ∈ I, IsOpen (V i) ∧ p.val i ∈ V i) :
    ∃ n, ∀ i ∈ I, i < n ∧ anchor G n i ∈ V i := by
  classical
  obtain ⟨s, hs⟩ := I.finite_toSet.bddAbove
  have le : ∀ i ∈ I, i < s+1 := fun _ hi ↦ Nat.lt_succ_of_le (hs hi)
  let J := I.filter fun i ↦ p.val i ≠ Sum.inl ()
  by_cases hJ : J.Nonempty
  · let i := J.max' hJ
    obtain ⟨hi, hx⟩ := Finset.mem_filter.mp (J.max'_mem hJ)
    obtain ⟨x, ex⟩ : ∃ x : G i, p.val i = Sum.inr x := by
      cases e : p.val i with
      | inl t => exact (hx (e.trans (by cases t; rfl))).elim
      | inr x => exact ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (G i)).exists_mem_open
      ((hV i hi).1.preimage (continuous_inr (X := Unit)))
      ⟨x, by rw [mem_preimage, ← ex]; exact (hV i hi).2⟩
    refine ⟨Nat.pair (Nat.pair i k + 1) (s+1), fun j hj ↦
      ⟨(le j hj).trans_le (Nat.right_le_pair _ _), ?_⟩⟩
    rw [anchor, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair]
    rcases lt_trichotomy j i with h | rfl | h
    · rw [insertPoint_of_lt G _ _ h, ← (p.property i).resolve_left hx j h]
      exact (hV j hj).2
    · rw [insertPoint_same]
      exact hk
    · rw [insertPoint_of_gt G _ _ h]
      have hj' : p.val j = Sum.inl () := by
        by_contra hne
        exact h.not_ge (J.le_max' _ (Finset.mem_filter.mpr ⟨hj, hne⟩))
      simpa only [hj'] using (hV j hj).2
  · refine ⟨Nat.pair 0 (s+1), fun j hj ↦
      ⟨(le j hj).trans_le (Nat.right_le_pair _ _), ?_⟩⟩
    have hj' : p.val j = Sum.inl () := by
      by_contra hne
      exact hJ ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩⟩
    rw [anchor, Nat.unpair_pair]
    simpa only [hj'] using (hV j hj).2

theorem contains_sheet {U : Set (space G)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ n, ∀ x, sheet G n x ∈ U := by
  obtain ⟨S, hs, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨p, hp⟩ := hu
  obtain ⟨I, V, hV, hS⟩ := isOpen_pi_iff.mp hs p.val hp
  obtain ⟨n, hn⟩ := approx G p I V hV
  refine ⟨n, fun x ↦ hS ?_⟩
  intro i hi
  change insertPoint G n _ x i ∈ V i
  rw [insertPoint_of_lt G _ _ (hn i hi).1]
  exact (hn i hi).2

theorem infinite_space : Infinite (space G) := by
  let f : ℕ → space G := fun n ↦ sheet G n (denseSeq (G n) 0)
  have ne : ∀ n m, n < m → f n ≠ f m := by
    intro n m h e
    have := congrArg (fun p : space G ↦ p.val m) e
    simp only [f, sheet, insertPoint_of_gt G _ _ h, insertPoint_same] at this
    contradiction
  refine Infinite.of_injective f fun n m h ↦ ?_
  exact le_antisymm (le_of_not_gt fun e ↦ ne m n e h.symm) (le_of_not_gt fun e ↦ ne n m e h)

/-- For a continuously embedded connected piece, some coordinate varies,
and the image is contained in the sheet at this coordinate. -/
theorem lands_in_sheet {n : ℕ} [Nontrivial (G n)] (f : G n → space G)
    (hc : Continuous f) (hf : Injective f) :
    ∃ m, ∃ g : G n → G m, Continuous g ∧ Injective g ∧ ∀ x, f x = sheet G m (g x) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (G n)
  have e : ∃ m, (f a).val m ≠ (f b).val m := by
    by_contra! h
    exact hab (hf (Subtype.ext (funext h)))
  obtain ⟨m, hm⟩ := e
  have mem (j : ℕ) (x : G n) (h : (f x).val j ≠ Sum.inl ()) :
      ∀ y, (f y).val j ≠ Sum.inl () := by
    let E : Set (G n) := {y | (f y).val j ≠ Sum.inl ()}
    have he : IsClopen E := by
      have hb : IsClopen ({Sum.inl ()} : Set (Unit ⊕ G j)) := by
        convert (isClopen_range_inl : IsClopen (range (Sum.inl : Unit → Unit ⊕ G j))) using 1
        ext z
        cases z <;> simp
      exact hb.compl.preimage ((continuous_apply j).comp (continuous_subtypeVal.comp hc))
    intro y
    exact (show y ∈ E from he.eq_univ ⟨x, h⟩ ▸ mem_univ y)
  have hm' (x : G n) : (f x).val m ≠ Sum.inl () := by
    by_cases ha : (f a).val m = Sum.inl ()
    · exact mem m b (fun e ↦ hm (ha.trans e.symm)) x
    · exact mem m a ha x
  let r : Unit ⊕ G m → G m := Sum.elim (fun _ ↦ denseSeq (G m) 0) id
  have hr : Continuous r := continuous_const.sumElim continuous_id
  let g : G n → G m := fun x ↦ r ((f x).val m)
  have hfg (x : G n) : f x = sheet G m (g x) := by
    apply Subtype.ext
    funext i
    change (f x).val i = insertPoint G m _ _ i
    rcases lt_trichotomy i m with h | rfl | h
    · rw [insertPoint_of_lt G _ _ h]
      exact ((f x).property m).resolve_left (hm' x) i h
    · rw [insertPoint_same]
      unfold g
      cases e : (f x).val i with
      | inl t => exact (hm' x (e.trans (by cases t; rfl))).elim
      | inr y => rfl
    · rw [insertPoint_of_gt G _ _ h]
      by_contra hne
      have all := mem i x hne
      have aux (y : G n) := ((f y).property i).resolve_left (all y) m h
      exact hm ((aux a).trans (aux b).symm)
  refine ⟨m, g, hr.comp ((continuous_apply m).comp (continuous_subtypeVal.comp hc)), ?_, hfg⟩
  intro x y e
  apply hf
  rw [hfg x, hfg y, e]

end Pieces

open Pieces

/-- An antichain of nontrivial connected metrizable compacta produces a compact
metric space in which no nonempty open set embeds off itself. -/
theorem exists_compact_no_disjoint_injection (G : ℕ → Type) [∀ n, TopologicalSpace (G n)]
    [∀ n, CompactSpace (G n)]
    [∀ n, MetrizableSpace (G n)] [∀ n, ConnectedSpace (G n)] [∀ n, Nontrivial (G n)]
    (h : ∀ n m, ∀ f : G n → G m, Continuous f → Injective f → n = m) :
    ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ CompactSpace X ∧ MetrizableSpace X ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ f : U → X,
        Continuous f → Injective f → ∃ x : U, f x ∈ U := by
  refine ⟨space G, inferInstance, infinite_space G, isCompact_iff_compactSpace.mp
    (isClosed_space G).isCompact, inferInstance, ?_⟩
  intro U ho hu f hc hf
  obtain ⟨n, hn⟩ := contains_sheet G ho hu
  let e : G n → U := fun x ↦ ⟨sheet G n x, hn x⟩
  have he : Continuous e := (continuous_sheet G n).subtype_mk _
  have hi : Injective e := fun _ _ h ↦ sheet_injective G n (congrArg Subtype.val h)
  obtain ⟨m, g, hg, hj, heq⟩ := lands_in_sheet G (f ∘ e) (hc.comp he) (hf.comp hi)
  obtain rfl := h n m g hg hj
  obtain ⟨x⟩ := (inferInstance : Nonempty (G n))
  refine ⟨e x, ?_⟩
  change (f ∘ e) x ∈ U
  rw [heq]
  exact hn _

end TopologyByExample.OpenProblems.Op0646

end
end
end _Consolidated_007

-- Source: TbeOp0850.lean
section _Consolidated_008

/-!
# An infinite discrete space has no pseudocompact Tychonoff t-equivalent

The discrete natural numbers refute TBE-OP-0850. This is also a counterexample to the
first clause of A. V. Arhangel'skii, *Cₚ-Theory*, in *Recent Progress in General Topology*
(1992), §3, Problem 18, p. 15. The Tychonoff convention in §1.2, p. 5, and the hypotheses
of that clause allow discrete spaces. This argument addresses neither the second clause
about kω-spaces nor the compact-space question restricted to nondiscrete domains.

For X Tychonoff, only finitely many evaluations are bounded above on a given nonempty
open subset of Cₚ(X).
Applied to a compact neighbourhood, this forces X to be finite. Applied to a member of
a countable closed cover with nonempty interior, it shows that when Cₚ(X) is Baire,
every functionally bounded subset of X is finite. This generalizes the category argument
in `DiscreteCpStability` to arbitrary Tychonoff spaces and arbitrary real powers.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

public section

open Set Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0850

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem continuous_eval (x : X) : Continuous (fun f : CpSpace X ↦ f.val x) :=
  (continuous_apply (A := fun _ : X ↦ ℝ) x).comp
    (show Continuous (fun f : CpSpace X ↦ f.val) from continuous_subtypeVal)

/-- Only finitely many evaluations can be bounded above on a set with interior. -/
theorem finite_of_bddAbove_eval [T35Space X] {U : Set (CpSpace X)}
    (hU : (interior U).Nonempty) {A : Set X}
    (hA : ∀ x ∈ A, BddAbove ((fun f : CpSpace X ↦ f.val x) '' U)) : A.Finite := by
  obtain ⟨f, hf⟩ := hU
  obtain ⟨V, hV, h⟩ := isOpen_induced_iff.mp (isOpen_interior (s := U))
  rw [← h] at hf
  obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.mp hV f.val hf
  refine s.finite_toSet.subset fun x hx ↦ ?_
  by_contra hxs
  obtain ⟨u, hu, hux, hus⟩ :=
    CompletelyRegularSpace.completely_regular x _ s.finite_toSet.isClosed hxs
  obtain ⟨b, hb⟩ := hA x hx
  let g : CpSpace X :=
    ⟨fun y ↦ (f.val y - (b + 1)) * (u y : ℝ) + (b + 1),
      ((f.property.sub continuous_const).mul hu.subtypeVal).add continuous_const⟩
  have hg : g ∈ interior U := by
    rw [← h]
    refine hsub (mem_pi.mpr fun y hy ↦ ?_)
    simpa [g, hus hy] using (ht y hy).2
  have hle : g.val x ≤ b := hb (mem_image_of_mem _ (interior_subset hg))
  exact (not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)) (by simpa [g, hux] using hle)

/-- A Baire pointwise function space forces every functionally bounded set to be finite. -/
theorem finite_of_bddAbove_image [T35Space X] [BaireSpace (CpSpace X)]
    {A : Set X} (hA : ∀ f : CpSpace X, BddAbove (f.val '' A)) : A.Finite := by
  let F (n : ℕ) := {f : CpSpace X | ∀ x ∈ A, f.val x ≤ n}
  have hc (n : ℕ) : IsClosed (F n) := by
    rw [show F n = ⋂ x ∈ A, {f : CpSpace X | f.val x ≤ n} by ext; simp [F]]
    exact isClosed_biInter fun x _ ↦ isClosed_le (continuous_eval x) continuous_const
  have hcover : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun f ↦ ?_
    obtain ⟨b, hb⟩ := hA f
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact mem_iUnion.mpr ⟨n, fun x hx ↦ (hb (mem_image_of_mem _ hx)).trans hn⟩
  have : Nonempty (CpSpace X) := ⟨⟨fun _ ↦ 0, continuous_const⟩⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  refine finite_of_bddAbove_eval hn fun x hx ↦ ⟨(n : ℝ), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hf x hx

private def discreteCp (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    CpSpace X ≃ₜ (X → ℝ) :=
  (Homeomorph.setCongr (show {f : X → ℝ | Continuous f} = univ from
    eq_univ_of_forall fun _ ↦ continuous_of_discreteTopology)).trans (Homeomorph.Set.univ _)

/-- The pointwise function space of a discrete space of any cardinality is Baire. -/
theorem baireSpace_cp_of_discrete [DiscreteTopology X] : BaireSpace (CpSpace X) := by
  have : BaireSpace (X → ℝ) := ProductRealBaire.baireSpace
  exact (discreteCp X).isOpenEmbedding.baireSpace

private theorem baireSpace_cp_of_tEquiv_discrete [DiscreteTopology X]
    (h : AreTEquivalent X Y) : BaireSpace (CpSpace Y) := by
  obtain ⟨e⟩ := h
  have : BaireSpace (CpSpace X) := baireSpace_cp_of_discrete
  exact e.symm.isOpenEmbedding.baireSpace

/-- A Tychonoff k-space has a Baire pointwise function space exactly when it is discrete. -/
theorem baireSpace_cp_iff_discrete [T35Space X] (hk : IsKSpace X) :
    BaireSpace (CpSpace X) ↔ DiscreteTopology X := by
  refine ⟨fun h ↦ discreteTopology_iff_forall_isClosed.mpr fun S ↦ hk S fun K hK ↦ ?_,
    fun _ ↦ baireSpace_cp_of_discrete⟩
  have hfin : K.Finite := finite_of_bddAbove_image fun f ↦ (hK.image f.property).bddAbove
  have := hfin.to_subtype
  exact isClosed_discrete _

/-- In any Tychonoff space t-equivalent to a discrete space every compact subset is finite. -/
theorem finite_of_isCompact_of_tEquiv_discrete [DiscreteTopology X] [T35Space Y]
    (h : AreTEquivalent X Y) {K : Set Y} (hK : IsCompact K) : K.Finite := by
  have : BaireSpace (CpSpace Y) := baireSpace_cp_of_tEquiv_discrete h
  exact finite_of_bddAbove_image fun f ↦ (hK.image f.property).bddAbove

/-- No infinite Tychonoff space is t-equivalent to a finite Tychonoff space. -/
theorem infinite_of_tEquiv [T35Space X] [Infinite X] [T35Space Y]
    (h : AreTEquivalent X Y) : Infinite Y := by
  obtain ⟨e⟩ := h
  refine not_finite_iff_infinite.mp fun hY ↦ ?_
  have : WeaklyLocallyCompactSpace (CpSpace X) :=
    (e.trans (discreteCp Y)).isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨K, hK, h₀⟩ := exists_compact_mem_nhds (X := CpSpace X)
    ⟨fun _ ↦ 0, continuous_const⟩
  exact (infinite_univ (α := X)) (finite_of_bddAbove_eval ⟨_, mem_interior_iff_mem_nhds.mpr h₀⟩
    fun x _ ↦ (hK.image (continuous_eval x)).bddAbove)

/-- An infinite discrete space cannot be t-equivalent to a pseudocompact Tychonoff space. -/
theorem not_tEquiv_pseudocompact [DiscreteTopology X] [Infinite X]
    [T35Space Y] [PseudocompactSpace Y] : ¬ AreTEquivalent X Y := by
  intro h
  have := infinite_of_tEquiv h
  have : BaireSpace (CpSpace Y) := baireSpace_cp_of_tEquiv_discrete h
  refine (infinite_univ (α := Y)) (finite_of_bddAbove_image fun f ↦ ?_)
  rw [image_univ]
  exact PseudocompactSpace.bddAbove_range ⟨f.val, f.property⟩

/-- The discrete natural numbers refute the unrestricted assertion of TBE-OP-0850. -/
theorem op0850 : ¬ TkachukCpVol4.MetrizableSigmaCompactTEquivToCompact := by
  intro h
  obtain ⟨Y, t, hY, hc, _, e⟩ := h ℕ inferInstance inferInstance inferInstance
  exact not_tEquiv_pseudocompact e

end TopologyByExample.OpenProblems.Solutions.TbeOp0850

end
end _Consolidated_008

-- Source: TbeOp3216/Linear.lean
section _Consolidated_009

/-!
# Linear homeomorphisms of function spaces: the catalogue forms

The mathematics is in `TopologyByExample.Theorems.CpLinear`. This file restates two of its results
with the catalogue's notions.

* `areUEquivalent_of_areLEquivalent`: `l`-equivalent spaces are `u`-equivalent.
* `pseudocompactSpace_of_areLEquivalent`: if `X` is pseudocompact and `l`-equivalent to `Y`, then
  `Y` is pseudocompact.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologyByExample.OpenProblems TopologyByExample.CpLinear
open TopologyByExample.OpenProblems.TkachukCpVol4

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `IsLinearCp` is the catalogue's `IsLinearCpMap`, written with `linAdd` and `linSmul`. -/
theorem isLinearCp_iff_isLinearCpMap {φ : CpSpace X → CpSpace Y} :
    IsLinearCp φ ↔ IsLinearCpMap φ :=
  Iff.rfl

/-- Linear homeomorphisms of function spaces are uniform homeomorphisms: `l`-equivalent spaces
are `u`-equivalent. -/
theorem areUEquivalent_of_areLEquivalent {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : AreLEquivalent X Y) : AreUEquivalent X Y := by
  obtain ⟨h, hl⟩ := h
  have hlin : IsLinearCp h.toEquiv := hl
  exact ⟨h.toEquiv, hlin.isPointwiseUniformContinuous h.continuous,
    hlin.symm.isPointwiseUniformContinuous h.symm.continuous⟩

/-- Pseudocompactness is preserved by linear homeomorphisms of function spaces: if `X` is
pseudocompact and `l`-equivalent to `Y`, then `Y` is pseudocompact. -/
theorem pseudocompactSpace_of_areLEquivalent {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PseudocompactSpace X] (h : AreLEquivalent X Y) :
    PseudocompactSpace Y :=
  pseudocompactSpace_of_lEquivalent h

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_009

-- Source: TbeOp3216/StoneCech.lean
section _Consolidated_010

/-!
# Extending functions on a pseudocompact space over its Stone–Čech compactification

For a pseudocompact space `P` every continuous real function `f` is bounded, so it extends to a
continuous function `ext f` on `StoneCech P`. We record the extension, its uniqueness, the
restriction `ofBeta` of a continuous function on `StoneCech P`, and a Hewitt-type statement: if
`P` is pseudocompact, countably many closed subsets of `StoneCech P` that cover the image of `P`
cover all of `StoneCech P`.

These are standard facts (Hewitt's characterization of pseudocompactness through `G_δ`-subsets
of the Stone–Čech compactification, cited by M. Krupski, arXiv:2211.13266, is of this kind;
Hewitt's paper was not read); the proofs here are the agents' own, not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologyByExample.OpenProblems

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

variable {P : Type*} [TopologicalSpace P]

/-- The canonical map of a space into its Stone–Čech compactification. -/
local notation "ι" => (stoneCechUnit : P → StoneCech P)

/-- A continuous function on a pseudocompact space is bounded. -/
theorem exists_bound [PseudocompactSpace P] (f : CpSpace P) : ∃ M : ℝ, ∀ x, |f.val x| ≤ M := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    PseudocompactSpace.bddAbove_and_bddBelow_range (X := P) ⟨f.val, f.property⟩
  refine ⟨max a (-b), fun x => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hb ⟨x, rfl⟩
    simp only [ContinuousMap.coe_mk] at this
    linarith [le_max_right a (-b)]
  · exact (ha ⟨x, rfl⟩).trans (le_max_left _ _)

/-- A chosen bound for a continuous function on a pseudocompact space. -/
noncomputable def bound [PseudocompactSpace P] (f : CpSpace P) : ℝ :=
  Classical.choose (exists_bound f)

/-- The chosen bound bounds the function. -/
theorem abs_le_bound [PseudocompactSpace P] (f : CpSpace P) (x : P) : |f.val x| ≤ bound f :=
  Classical.choose_spec (exists_bound f) x

/-- The function `f` viewed as a map into the compact interval `[-bound f, bound f]`. -/
noncomputable def toIcc [PseudocompactSpace P] (f : CpSpace P) : P → Icc (-bound f) (bound f) :=
  fun x => ⟨f.val x, abs_le.1 (abs_le_bound f x)⟩

/-- The function viewed in its bounding interval is continuous. -/
theorem continuous_toIcc [PseudocompactSpace P] (f : CpSpace P) : Continuous (toIcc f) :=
  f.property.subtype_mk _

/-- The continuous extension of a continuous function on a pseudocompact space `P` to its
Stone–Čech compactification. -/
noncomputable def ext [PseudocompactSpace P] (f : CpSpace P) : StoneCech P → ℝ :=
  fun p => Subtype.val (stoneCechExtend (continuous_toIcc f) p)

/-- The extension to the Stone–Čech compactification is continuous. -/
theorem continuous_ext [PseudocompactSpace P] (f : CpSpace P) : Continuous (ext f) :=
  continuous_subtypeVal.comp (continuous_stoneCechExtend _)

/-- The extension agrees with the function on the image of `P`. -/
@[simp]
theorem ext_unit [PseudocompactSpace P] (f : CpSpace P) (x : P) : ext f (ι x) = f.val x := by
  simp only [ext, stoneCechExtend_stoneCechUnit, toIcc]

/-- Two continuous functions on `StoneCech P` agreeing on the image of `P` are equal. -/
theorem eq_of_unit {F G : StoneCech P → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, F (ι x) = G (ι x)) : F = G :=
  Continuous.ext_on denseRange_stoneCechUnit hF hG (by rintro _ ⟨x, rfl⟩; exact h x)

/-- Uniqueness of the extension. -/
theorem ext_eq [PseudocompactSpace P] (f : CpSpace P) {F : StoneCech P → ℝ} (hF : Continuous F)
    (h : ∀ x, F (ι x) = f.val x) : ext f = F :=
  eq_of_unit (continuous_ext f) hF (fun x => by rw [ext_unit, h])

/-- The restriction to `P` of a continuous function on `StoneCech P`. -/
def ofBeta {F : StoneCech P → ℝ} (hF : Continuous F) : CpSpace P :=
  ⟨F ∘ ι, hF.comp continuous_stoneCechUnit⟩

/-- Values of the restriction. -/
@[simp]
theorem ofBeta_val {F : StoneCech P → ℝ} (hF : Continuous F) (x : P) :
    (ofBeta hF).val x = F (ι x) := rfl

/-- Extending the restriction of a continuous function on `StoneCech P` gives it back. -/
@[simp]
theorem ext_ofBeta [PseudocompactSpace P] {F : StoneCech P → ℝ} (hF : Continuous F) :
    ext (ofBeta hF) = F :=
  ext_eq _ hF (fun _ => rfl)

/-- The constant function in `C_p(P)`. -/
def constCp (c : ℝ) : CpSpace P := ⟨fun _ => c, continuous_const⟩

/-- The extension of a constant function is constant. -/
@[simp]
theorem ext_constCp [PseudocompactSpace P] (c : ℝ) : ext (constCp (P := P) c) = fun _ => c :=
  ext_eq _ continuous_const (fun _ => rfl)

/-- Urysohn's lemma in the compact Hausdorff space `StoneCech P`. -/
theorem exists_urysohn {s t : Set (StoneCech P)} (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) :
    ∃ u : StoneCech P → ℝ, Continuous u ∧ EqOn u 0 s ∧ EqOn u 1 t ∧ ∀ p, u p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨u, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hs ht hst
  exact ⟨u, u.continuous, h0, h1, h01⟩

/-- Hewitt-type lemma: for a pseudocompact `P`, countably many closed subsets of `StoneCech P`
covering the image of `P` cover `StoneCech P`. -/
theorem iUnion_eq_univ_of_closed [PseudocompactSpace P] (C : ℕ → Set (StoneCech P))
    (hC : ∀ k, IsClosed (C k)) (hP : ∀ x, ∃ k, ι x ∈ C k) : (⋃ k, C k) = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_contra hp
  simp only [mem_iUnion, not_exists] at hp
  have hu : ∀ k, ∃ u : StoneCech P → ℝ, Continuous u ∧ u p = 0 ∧ EqOn u 1 (C k) ∧
      ∀ q, u q ∈ Icc (0 : ℝ) 1 := fun k => by
    obtain ⟨u, hu, h0, h1, h01⟩ := exists_urysohn isClosed_singleton (hC k)
      (disjoint_singleton_left.2 (hp k))
    exact ⟨u, hu, h0 rfl, h1, h01⟩
  choose u hu hu0 hu1 hu01 using hu
  set w : StoneCech P → ℝ := fun q => ∑' k, (1 / 2 : ℝ) ^ k * u k q with hw
  have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbd : ∀ k q, ‖(1 / 2 : ℝ) ^ k * u k q‖ ≤ (1 / 2 : ℝ) ^ k := fun k q => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have := hu01 k q
    rw [abs_of_nonneg this.1]
    exact mul_le_of_le_one_right (by positivity) this.2
  have hwc : Continuous w :=
    continuous_tsum (fun k => continuous_const.mul (hu k)) hsum hbd
  have hwp : w p = 0 := by simp only [hw, one_div, inv_pow, hu0, mul_zero, tsum_zero]
  have hpos : ∀ x, 0 < w (ι x) := fun x => by
    obtain ⟨k, hk⟩ := hP x
    have hs : Summable (fun j => (1 / 2 : ℝ) ^ j * u j (ι x)) :=
      Summable.of_norm_bounded hsum (fun j => hbd j _)
    refine lt_of_lt_of_le ?_ (hs.le_tsum k (fun j _ => mul_nonneg (by positivity)
      (hu01 j _).1))
    rw [hu1 k hk, Pi.one_apply, mul_one]
    positivity
  -- `1 / w` is continuous and unbounded on `P`
  have hc : Continuous fun x => 1 / w (ι x) :=
    continuous_const.div (hwc.comp continuous_stoneCechUnit) (fun x => (hpos x).ne')
  obtain ⟨M, hM⟩ := exists_bound (P := P) ⟨_, hc⟩
  have hopen : IsOpen {q | w q < 1 / (|M| + 1)} := isOpen_lt hwc continuous_const
  have hmem : p ∈ {q | w q < 1 / (|M| + 1)} := by
    simp only [mem_ofPred_eq, hwp]; positivity
  obtain ⟨_, hq, ⟨x, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty _ hopen ⟨p, hmem⟩
  have h1 := hM x
  simp only [mem_ofPred_eq] at hq
  have hx := hpos x
  rw [abs_of_pos (by positivity)] at h1
  have : |M| + 1 < 1 / w (ι x) := by
    rw [lt_div_iff₀ hx]
    calc (|M| + 1) * w (ι x) < (|M| + 1) * (1 / (|M| + 1)) :=
          mul_lt_mul_of_pos_left hq (by positivity)
      _ = 1 := by field_simp
  linarith [le_abs_self M]

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_010

-- Source: CpFiniteImage/Fort.lean
section _Consolidated_011

/-!
# A σ-compact image of functions on the one-point compactification

Subtract the value at infinity, then discard values at most one and clip the remainder to
the unit interval. Continuity at infinity makes the resulting support finite. Conversely,
any finite list of prescribed coordinates is attained by a continuous finite perturbation.

This file was written by Codex (OpenAI's GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter Topology Function _root_.OnePoint

namespace TopologyByExample.OpenProblems.Solutions.FiniteCoordinates

variable (D : Type) [TopologicalSpace D] [DiscreteTopology D]

/-- There is a continuous surjection from functions on `A(D)` to the finite-support cube. -/
theorem fort_surjection : ∃ φ : CpSpace (_root_.OnePoint D) → Y D, Continuous φ ∧ Surjective φ := by
  classical
  let jump (f : CpSpace (_root_.OnePoint D)) (d : D) := f.val d - f.val ∞
  have hfin (f : CpSpace (_root_.OnePoint D)) : {d | clip (jump f d) ≠ 0}.Finite := by
    have ht := (continuous_iff_from_discrete f.val).mp f.property
    have he := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht 1 zero_lt_one)
    refine he.subset fun d hd hsmall ↦ hd (clip_zero ?_)
    exact (le_abs_self _).trans (le_of_lt (by simpa only [Real.dist_eq] using hsmall))
  let φ (f : CpSpace (_root_.OnePoint D)) : Y D := ⟨fun d ↦ clip (jump f d), hfin f⟩
  have ev (d : _root_.OnePoint D) : Continuous fun f : CpSpace (_root_.OnePoint D) ↦ f.val d :=
    (continuous_apply d).comp continuous_subtypeVal
  refine ⟨φ, (continuous_pi fun d : D ↦ continuous_clip.comp
    ((ev (d : _root_.OnePoint D)).sub (ev ∞))).subtype_mk _, ?_⟩
  intro y
  let v (d : D) : ℝ := if y.val d = 0 then 0 else (y.val d : ℝ) + 1
  have hv : Tendsto v cofinite (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [y.property.eventually_cofinite_notMem] with d hd
    simp only [ne_eq, show y.val d = 0 from not_not.mp hd, ↓reduceIte, v]
  let g := continuousMapMkDiscrete v 0 hv
  refine ⟨⟨g, g.continuous⟩, Subtype.ext (funext fun d ↦ ?_)⟩
  change clip (v d - 0) = y.val d
  by_cases hy : y.val d = 0
  · simp [v, hy, clip_zero (by norm_num : (0:ℝ) ≤ 1)]
  · simpa [v, hy] using clip_shift (y.val d)

private abbrev D₀ := WithDiscreteTopology ℝ
private instance : Uncountable D₀ := (WithTopology.equiv ℝ ⊥).uncountable_iff.mpr inferInstance

/-- Tkachuk's Eberlein domain question has a negative answer. -/
theorem not_eberlein : ¬ TkachukCpVol4.EberleinCpSigmaCompactImageCosmic := by
  obtain ⟨φ, hc, hs⟩ := fort_surjection D₀
  intro h
  exact no_network D₀ (h (_root_.OnePoint D₀) (Y D₀) inferInstance
    CompactHausdorff.fort_eberleinCompact inferInstance (sigmaCompact D₀) ⟨φ, hc, hs⟩).2.2

/-- The same space is Corson compact. -/
theorem not_corson : ¬ TkachukCpVol4.CorsonCpSigmaCompactImageCosmic := by
  obtain ⟨φ, hc, hs⟩ := fort_surjection D₀
  have : EberleinCompactSpace (_root_.OnePoint D₀) := CompactHausdorff.fort_eberleinCompact
  intro h
  exact no_network D₀ (h (_root_.OnePoint D₀) (Y D₀) inferInstance
    CompactHausdorff.eberleinCompact_corsonCompact inferInstance (sigmaCompact D₀) ⟨φ, hc, hs⟩).2.2

end TopologyByExample.OpenProblems.Solutions.FiniteCoordinates

end
end _Consolidated_011

-- Source: CpFiniteImage/OnePointLindelofSigma.lean
section _Consolidated_012

/-!
# The pointwise function space on a one-point compactification of a discrete space

A function on the discrete part extends continuously with value zero at infinity exactly
when, for each positive threshold, only finitely many coordinates exceed it in absolute
value. Record a sequence of bounds on the numbers of such coordinates. For a fixed bound
the condition is closed in a compact cube. All continuous functions are recovered by
rescaling and adding their value at infinity.

This file was written by Codex (OpenAI's GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace Set Filter Function
open scoped OnePoint

namespace TopologyByExample.OpenProblems.Solutions.OnePointLindelofSigma

open FiniteCoordinates

private abbrev K (D : Type) := D → Icc (-1 : ℝ) 1
private abbrev M := (ℕ → ℕ) × ℝ × ℝ
private def threshold (k : ℕ) : ℝ := 1 / (k + 1)
private def large {D : Type} (k : ℕ) (h : K D) (d : D) : Prop := threshold k < |(h d : ℝ)|

private def F (D : Type) : Set (K D × M) := {p | ∀ k, p.1 ∈ atMost D (large k) (p.2.1 k)}

private theorem closed (D : Type) : IsClosed (F D) := by
  have key (k n : ℕ) : IsClosed (atMost D (large k) n) :=
    isClosed_atMost D _ (fun d => isOpen_lt continuous_const
      ((continuous_subtypeVal.comp (continuous_apply d)).abs)) n
  have h (k n : ℕ) : IsClosed {p : K D × M | p.2.1 k ≠ n} := by
    have hc : Continuous (fun p : K D × M => p.2.1 k) := by fun_prop
    exact (isClosed_discrete ({j : ℕ | j ≠ n})).preimage hc
  have heq : F D = ⋂ k : ℕ, ⋂ n : ℕ, {p : K D × M | p.2.1 k ≠ n} ∪
      Prod.fst ⁻¹' atMost D (large k) n := by
    ext p
    simp only [F, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage]
    exact ⟨fun h k n => or_iff_not_imp_left.mpr (fun hh => (not_not.mp hh) ▸ h k),
      fun h k => (h k _).resolve_left (not_not.mpr rfl)⟩
  rw [heq]
  exact isClosed_iInter fun k => isClosed_iInter fun n => (h k n).union ((key k n).preimage
    continuous_fst)

private theorem tends {D : Type} {p : K D × M} (hp : p ∈ F D) :
    Tendsto (fun d => (p.1 d : ℝ)) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hfin := finite_of_mem_atMost D (hp k)
  filter_upwards [hfin.compl_mem_cofinite] with d hd
  have hle : |(p.1 d : ℝ)| ≤ threshold k := le_of_not_gt hd
  simpa only [Real.dist_eq, sub_zero] using hle.trans_lt hk

private def convertPoint {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (p : F D) : CpSpace (OnePoint D) := by
  let f : C(OnePoint D, ℝ) := OnePoint.continuousMapMkDiscrete (fun d => (p.val.1 d : ℝ)) 0
    (tends p.property)
  exact ⟨fun x => p.val.2.2.1 * f x + p.val.2.2.2,
    (continuous_const.mul f.continuous).add continuous_const⟩

private theorem cont {D : Type} [TopologicalSpace D] [DiscreteTopology D] :
    Continuous (convertPoint (D := D)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  induction x using OnePoint.rec with
  | infty =>
    change Continuous (fun p : F D => p.val.2.2.1 * 0 + p.val.2.2.2)
    fun_prop
  | coe d =>
    change Continuous (fun p : F D => p.val.2.2.1 * (p.val.1 d : ℝ) + p.val.2.2.2)
    fun_prop

private theorem onto {D : Type} [TopologicalSpace D] [DiscreteTopology D] :
    Surjective (convertPoint (D := D)) := by
  intro g
  let v : C(OnePoint D, ℝ) := ⟨fun x => g.val x - g.val ∞, g.property.sub continuous_const⟩
  let s : ℝ := ‖v‖ + 1
  have hs : 0 < s := by dsimp only [s]; positivity
  have bound (d : D) : v d / s ∈ Icc (-1 : ℝ) 1 := by
    have h := v.norm_coe_le_norm (d : OnePoint D)
    rw [Real.norm_eq_abs, abs_le] at h
    exact ⟨(le_div_iff₀ hs).mpr (by dsimp only [s]; linarith),
      (div_le_iff₀ hs).mpr (by dsimp only [s]; linarith)⟩
  let h : K D := fun d => ⟨_, bound d⟩
  have hlim : Tendsto (fun d : D => (h d : ℝ)) cofinite (𝓝 0) := by
    have ht := ((OnePoint.continuous_iff_from_discrete v).mp v.continuous).div_const s
    simpa [h, v] using ht
  have finite (k : ℕ) : {i | large k h i}.Finite := by
    have hk : 0 < threshold k := by unfold threshold; positivity
    have hh := (Metric.tendsto_nhds.mp hlim) _ hk
    rw [Filter.eventually_cofinite] at hh
    exact hh.subset fun i hi hn => by
      change threshold k < |(h i : ℝ)| at hi
      exact hi.not_gt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hn)
  choose b hb using fun k => mem_atMost_of_finite D (P := large k) (z := h) (finite k)
  let p : F D := ⟨(h, b, s, g.val ∞), hb⟩
  refine ⟨p, Subtype.ext (funext fun x => ?_)⟩
  induction x using OnePoint.rec with
  | infty => change s * 0 + g.val ∞ = g.val ∞; ring
  | coe d =>
    change s * ((g.val d - g.val ∞) / s) + g.val ∞ = g.val d
    field_simp
    ring

/-- The pointwise real-valued function space on a discrete one-point compactification
is a Lindelöf Σ-space. -/
theorem lindelofSigma_cp_onePoint (D : Type) [TopologicalSpace D] [DiscreteTopology D] :
    IsLindelofSigmaSpace (CpSpace (OnePoint D)) :=
  ⟨(inferInstance : T35Space {f : OnePoint D → ℝ // Continuous f}), K D, M, inferInstance,
    inferInstance, F D, convertPoint, inferInstance, inferInstance, inferInstance, inferInstance,
    closed D, cont, onto⟩

end TopologyByExample.OpenProblems.Solutions.OnePointLindelofSigma

end
end _Consolidated_012

-- Source: OkunevImage/Series.lean
section _Consolidated_013

/-!
# A geometric series of finite profiles

Elements of the finite-support unit cube extend continuously by zero to the one-point
compactification of the discrete coordinate set. A uniformly convergent geometric series
turns a sequence of profiles into a continuous function, with continuous evaluations in its
parameters. Every positive contraction vanishing at infinity is represented in this way.
Assign each nonzero coordinate to the unique dyadic interval containing its value. Only
finitely many coordinates are assigned to a given interval.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter Topology Function _root_.OnePoint

namespace TopologyByExample.OpenProblems.Solutions.OkunevSeries

open FiniteCoordinates (Y)
variable {D : Type} [TopologicalSpace D] [DiscreteTopology D]

/-- A finite profile extends continuously by zero at infinity. -/
def toMap (v : Y D) : C(_root_.OnePoint D, ℝ) :=
  continuousMapMkDiscrete (fun d ↦ (v.val d : ℝ)) 0 (by
    apply tendsto_const_nhds.congr'
    filter_upwards [v.property.eventually_cofinite_notMem] with d hd
    simp only [ne_eq, show v.val d = 0 from not_not.mp hd, Icc.coe_zero])

private theorem bounded (v : Y D) (x : _root_.OnePoint D) : ‖toMap v x‖ ≤ 1 := by
  induction x using OnePoint.rec with
  | infty => change ‖(0 : ℝ)‖ ≤ 1; norm_num
  | coe d =>
    change ‖(v.val d : ℝ)‖ ≤ 1
    simpa only [ne_eq, Real.norm_eq_abs,
        abs_of_nonneg (v.val d).property.1] using (v.val d).property.2

private theorem toMap_continuous (x : _root_.OnePoint D) : Continuous fun v : Y D ↦ toMap v x := by
  induction x using OnePoint.rec with
  | infty => exact continuous_const
  | coe d => exact continuous_subtypeVal.comp ((continuous_apply d).comp continuous_subtypeVal)

/-- Weight of level n in the geometric series. -/
abbrev wt (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- A geometric series of profiles, each extended by zero at infinity. -/
def decode (v : ℕ → Y D) (x : _root_.OnePoint D) : ℝ := ∑' n, wt n * toMap (v n) x

private theorem decay : Summable wt := summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem majorant (v : Y D) (x : _root_.OnePoint D) (n : ℕ) :
    ‖wt n * toMap v x‖ ≤ wt n := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ wt n by positivity)]
  exact mul_le_of_le_one_right (by positivity) (bounded v x)

/-- At each fixed point, the sum varies continuously with the profile parameters. -/
theorem continuous_decode_left (x : _root_.OnePoint D) : Continuous fun v : ℕ → Y D ↦ decode v x :=
  continuous_tsum (fun n ↦ continuous_const.mul ((toMap_continuous x).comp (continuous_apply n)))
    decay (fun n v ↦ majorant (v n) x n)

/-- For fixed parameters the sum is continuous on the compactification. -/
theorem continuous_decode_right (v : ℕ → Y D) : Continuous (decode v) :=
  continuous_tsum (fun n ↦ continuous_const.mul (toMap (v n)).continuous)
    decay (fun n x ↦ majorant (v n) x n)

/-- Every positive contraction tending to zero at infinity is a decoded sequence.
Each nonzero coordinate is assigned to one sufficiently large dyadic level. -/
theorem encode (h : D → ℝ) (hh : ∀ d, h d ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto h cofinite (𝓝 0)) :
    ∃ v : ℕ → Y D, ∀ d : D, decode v d = h d := by
  classical
  have band (d : D) (hp : 0 < h d) : ∃ n : ℕ, wt (n + 1) < h d ∧ h d ≤ wt n :=
    exists_nat_pow_near_of_lt_one hp (hh d).2 (by norm_num) (by norm_num)
  let idx (d : D) := if hp : 0 < h d then (band d hp).choose else 0
  have bounds (d) (hp : 0 < h d) : wt (idx d + 1) < h d ∧ h d ≤ wt (idx d) := by
    simpa [idx, hp] using (band d hp).choose_spec
  let val (n : ℕ) (d : D) : unitInterval :=
    if he : idx d = n ∧ 0 < h d then ⟨h d / wt n, div_nonneg (hh d).1 (by positivity),
      (div_le_one (by positivity)).mpr (he.1 ▸ (bounds d he.2).2)⟩ else 0
  have finite (n) : {d | val n d ≠ 0}.Finite := by
    have ht' := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht (wt (n + 1)) (by positivity))
    refine ht'.subset ?_
    intro d hd hsmall
    by_cases he : idx d = n ∧ 0 < h d
    · have hlt := he.1 ▸ (bounds d he.2).1
      exact hlt.not_ge (by simpa [Real.dist_eq, abs_of_nonneg (hh d).1] using hsmall.le)
    · exact hd (by simp only [he, ↓reduceDIte, val])
  let v (n) : Y D := ⟨val n, finite n⟩
  refine ⟨v, fun d ↦ ?_⟩
  change (∑' n, wt n * (val n d : ℝ)) = h d
  rw [tsum_eq_single (idx d) (fun n hn ↦ by simp [val, Ne.symm hn])]
  by_cases hp : 0 < h d
  · simpa [val, hp] using mul_div_cancel₀ (h d) (show wt (idx d) ≠ 0 by positivity)
  · simp [val, le_antisymm (le_of_not_gt hp) (hh d).1]

/-- Every decoded series vanishes at the added point. -/
@[simp] theorem decode_infty (v : ℕ → Y D) : decode v ∞ = 0 := by
  change (∑' n, wt n * (0 : ℝ)) = 0
  simp only [mul_zero, tsum_zero]

end TopologyByExample.OpenProblems.Solutions.OkunevSeries

end
end _Consolidated_013

-- Source: TbeOp0449/Rigid/Codes.lean
section _Consolidated_014

/-!
# Closed relations coding partial continuous functions

At a point of the original domain the closure of the graph has a singleton
section. These sections suffice to test every partial continuous map, even
when its domain is an arbitrary subset.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Cardinal Topology Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

/-- A closed relation on the square. -/
abbrev Code := {s : Set (Z × Z) // IsClosed s}

/-- The relation has exactly the indicated value at the given point. -/
def Reads (q : Code) (x y : Z) : Prop := (x, y) ∈ q.val ∧ ∀ z, (x, z) ∈ q.val → z = y

/-- A total function agreeing with every singleton section. -/
def eval (q : Code) (x : Z) : Z := by
  classical
  exact if h : ∃ y, (x, y) ∈ q.val then h.choose else (0, 0)

/-- Singleton sections determine the value regardless of the default. -/
theorem Reads.eq {q : Code} {x y : Z} (h : Reads q x y) : eval q x = y := by
  have he : ∃ z, (x, z) ∈ q.val := ⟨y, h.1⟩
  rw [eval, dite_eq_left he]
  exact h.2 _ he.choose_spec

/-- Code a map by closing its graph. -/
def code {s : Set Z} (f : s → Z) : Code :=
  ⟨closure (range fun x : s ↦ (x.val, f x)), isClosed_closure⟩

/-- Continuity on the domain excludes additional values there. -/
theorem reads_code {s : Set Z} {f : s → Z} (hf : Continuous f) (x : s) :
    Reads (code f) x.val (f x) := by
  refine ⟨subset_closure (mem_range_self x), ?_⟩
  intro y hy
  by_contra hne
  obtain ⟨U, V, hu, hv, hxu, hyv, hd⟩ := t2_separation (Ne.symm hne)
  obtain ⟨W, hw, he⟩ := isOpen_induced_iff.mp (hu.preimage hf)
  have hx : x ∈ Subtype.val ⁻¹' W := he.symm ▸ (show x ∈ f ⁻¹' U from hxu)
  obtain ⟨_, ⟨h1, h2⟩, z, rfl⟩ := mem_closure_iff.mp hy _ (hw.prod hv) ⟨hx, hyv⟩
  have hz : z ∈ Subtype.val ⁻¹' W := h1
  rw [he] at hz
  exact hd.notMem_of_mem_left hz h2

/-- The initial ordinal of the continuum, as a well-ordered type. -/
abbrev Stage := (𝔠 : Cardinal.{0}).ord.ToType

/-- Every stage has fewer than continuum many predecessors. -/
theorem prev_small (i : Stage) : #(Iio i) < 𝔠 := by
  have he : #Stage = 𝔠 := by simp only [Stage, mk_toType, card_ord]
  exact (Cardinal.mk_Iio_lt i (by rw [he, Ordinal.type_toType])).trans_eq he

open TopologicalSpace in
private theorem code_small : #Code ≤ 𝔠 := by
  obtain ⟨B, hb, _, ht⟩ := exists_countable_basis (Z × Z)
  let test := fun q : Code ↦ {U : B | U.val ⊆ q.valᶜ}
  have recover (q : Code) : q.valᶜ = ⋃ U ∈ test q, U.val := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ h ↦ h)
    intro x hx
    obtain ⟨U, hu, hxu, hsub⟩ := ht.isOpen_iff.mp q.property.isOpen_compl x hx
    exact mem_iUnion₂.mpr ⟨⟨U, hu⟩, hsub, hxu⟩
  have hin : Injective test := by
    intro p q he
    apply Subtype.ext
    apply compl_injective
    rw [recover p, recover q, he]
  refine (mk_le_of_injective hin).trans ?_
  rw [mk_set]
  exact (power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.mpr hb)).trans
    two_power_aleph0.le

/-- Enumerate all countable sequences of codes, allowing repetitions. -/
theorem enumerate : ∃ Q : Stage → ℕ → Code, Surjective Q := by
  have hi : Nonempty (ℕ → Code) := ⟨fun _ ↦ ⟨∅, isClosed_empty⟩⟩
  obtain ⟨e⟩ : Nonempty ((ℕ → Code) ↪ Stage) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_arrow, mk_nat, lift_id, lift_id, mk_toType, card_ord]
    exact (power_le_power_right code_small).trans continuum_power_aleph0.le
  exact ⟨_, (leftInverse_invFun e.injective).surjective⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

end
end _Consolidated_014

-- Source: TbeOp0449/Selections.lean
section _Consolidated_015

/-!
# Continuous selections of the supports of rows

On each fixed support-size stratum, disjoint open neighborhoods of the entries keep
separating them locally. Second countability reduces these neighborhoods to a countable
family. A neighborhood selects continuously on the full set where it singles out an entry.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

open TopologicalSpace

variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- A nonzero evaluation of a test function supported in an open set witnesses that the
row meets that set. Complete regularity supplies a test isolating any prescribed entry. -/
private theorem hits_open [T35Space X]
    (T : CpSpace X → CpSpace Y) (a : Y → X →₀ ℝ)
    (ha : ∀ (f : CpSpace X) (y : Y), (T f).val y = ∑ x ∈ (a y).support, a y x * f.val x)
    (g : P → Y) (hg : Continuous g) (U : Set X) (hu : IsOpen U) :
    IsOpen {p | ∃ x ∈ (a (g p)).support, x ∈ U} := by
  classical
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨x, hx, hxu⟩
  let K : Set X := Uᶜ ∪ ↑((a (g p)).support.erase x)
  have hk : IsClosed K := hu.isClosed_compl.union (Finset.finite_toSet _).isClosed
  obtain ⟨u, huc, hu0, hu1⟩ := CompletelyRegularSpace.completely_regular x K hk (by simp [K, hxu])
  let f : CpSpace X := ⟨fun y => 1 - (u y : ℝ), continuous_const.sub huc.subtypeVal⟩
  have hf (y : X) (hy : y ∈ K) : f.val y = 0 := by
    have e : u y = 1 := hu1 hy
    simp only [e, Icc.coe_one, sub_self, f]
  refine ⟨{q | (T f).val (g q) ≠ 0}, ?_, isOpen_ne_fun ((T f).property.comp hg)
    continuous_const, ?_⟩
  · intro q hq
    by_contra h
    apply hq
    rw [ha]
    exact Finset.sum_eq_zero fun y hy =>
      mul_eq_zero_of_right _ (hf y (.inl (fun h' => h ⟨y, hy, h'⟩)))
  · change (T f).val (g p) ≠ 0
    rw [ha, Finset.sum_eq_single_of_mem x hx]
    · simpa [f, hu0] using Finsupp.mem_support_iff.mp hx
    · intro y hy hyx
      exact mul_eq_zero_of_right _ (hf y (.inr (Finset.mem_erase.mpr ⟨hyx, hy⟩)))

omit [TopologicalSpace X] in
/-- When as many points as disjoint neighborhoods meet them all, there is one per set. -/
private theorem isolate (A B : Finset X) (U : X → Set X)
    (hu : (↑A : Set X).PairwiseDisjoint U) (he : A.card = B.card)
    (hh : ∀ i ∈ A, ∃ x ∈ B, x ∈ U i) (x : X) (hx : x ∈ B) :
    ∃ i ∈ A, x ∈ U i ∧ ∀ y ∈ B, y ∈ U i → y = x := by
  have aux (i : A) : ∃ y : B, y.val ∈ U i := by
    obtain ⟨y, hy, hy'⟩ := hh i i.property
    exact ⟨⟨y, hy⟩, hy'⟩
  choose z hz using aux
  have huniq (i j : A) (h : (z j).val ∈ U i) : i = j :=
    Subtype.ext (hu.elim i.property j.property fun hd =>
      Set.disjoint_left.mp hd h (hz j))
  have hinj : Injective z := fun i j e => huniq i j (e ▸ hz i)
  have hsurj := ((Fintype.bijective_iff_injective_and_card z).mpr
    ⟨hinj, by simpa only [Fintype.card_coe] using he⟩).2
  obtain ⟨i, hi⟩ := hsurj ⟨x, hx⟩
  refine ⟨i, i.property, ?_, ?_⟩
  · simpa only [hi] using hz i
  · intro y hy hy'
    obtain ⟨j, hj⟩ := hsurj ⟨y, hy⟩
    have hij := huniq i j (by simpa only [hj] using hy')
    subst j
    exact congrArg Subtype.val (hj.symm.trans hi)


/-- Choose countably many open sets that isolate all entries of a finite-valued map with
open hit sets. The countable subcover on each stratum only uses centers on that stratum. -/
private theorem separators [SecondCountableTopology P] [T2Space X]
    (F : P → Finset X) (ho : ∀ U : Set X, IsOpen U → IsOpen {p | ∃ x ∈ F p, x ∈ U}) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ ∀ p x, x ∈ F p →
      ∃ n, x ∈ U n ∧ ∀ y ∈ F p, y ∈ U n → y = x := by
  classical
  choose U hu hd using fun p => (F p).finite_toSet.t2_separation
  let V (p : P) : Set P := ⋂ i ∈ F p, {q | ∃ x ∈ F q, x ∈ U p i}
  have hv (p : P) : IsOpen (V p) :=
    isOpen_biInter_finset fun i _ => ho _ (hu p i).2
  let S (n : ℕ) := {p | (F p).card = n}
  have cov (n : ℕ) : S n ⊆ ⋃ p : S n, V p.val := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_iInter₂.mpr fun i hi => ⟨i, hi, (hu p i).1⟩⟩
  choose C hc hcov using fun n =>
    (HereditarilyLindelofSpace.isLindelof (S n)).elim_countable_subcover
      (fun p : S n => V p.val) (fun p => hv p) (cov n)
  let A : Set (Set X) := ⋃ n, ⋃ p ∈ C n, U p.val '' (↑(F p.val) : Set X)
  have ha : A.Countable :=
    countable_iUnion fun n => (hc n).biUnion fun p _ =>
      ((F p.val).finite_toSet.image (U p.val)).countable
  obtain ⟨W, hw⟩ := (ha.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
  refine ⟨W, ?_, ?_⟩
  · intro n
    have h : W n ∈ insert ∅ A := hw.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp h with h | h
    · rw [h]
      exact isOpen_empty
    · obtain ⟨k, hk⟩ := mem_iUnion.mp h
      obtain ⟨p, _, i, _, hi⟩ := mem_iUnion₂.mp hk
      rw [← hi]
      exact (hu p.val i).2
  · intro q x hx
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (hcov (F q).card (show q ∈ S (F q).card from rfl))
    obtain ⟨i, hi, hxi⟩ := isolate (F p.val) (F q) (U p.val) (hd p.val)
      p.property (mem_iInter₂.mp hq) x hx
    have hA : U p.val i ∈ A := mem_iUnion.mpr
      ⟨(F q).card, mem_iUnion₂.mpr ⟨p, hp, i, hi, rfl⟩⟩
    have hW : U p.val i ∈ range W := hw ▸ mem_insert_of_mem ∅ hA
    obtain ⟨n, hn⟩ := hW
    exact ⟨n, hn.symm ▸ hxi⟩


/-- Along a continuous family parametrized by a second countable space, countably many
continuous partial functions enumerate all the points supporting the rows. -/
theorem selections [SecondCountableTopology P] [T35Space X]
    (T : CpSpace X → CpSpace Y) (a : Y → X →₀ ℝ)
    (ha : ∀ (f : CpSpace X) (y : Y), (T f).val y = ∑ x ∈ (a y).support, a y x * f.val x)
    (g : P → Y) (hg : Continuous g) :
    ∃ (s : ℕ → Set P) (f : ∀ n, s n → X), (∀ n, Continuous (f n)) ∧
      ∀ p x, x ∈ (a (g p)).support → ∃ (n : ℕ) (v : s n), v.val = p ∧ f n v = x := by
  classical
  let F (p : P) := (a (g p)).support
  have ho := hits_open T a ha g hg
  obtain ⟨U, hu, hc⟩ := separators F ho
  let s (n : ℕ) := {p | ∃! x, x ∈ F p ∧ x ∈ U n}
  have hs (n : ℕ) (p : s n) : ∃! x, x ∈ F p.val ∧ x ∈ U n := p.property
  choose f hf using fun n p => (hs n p).exists
  refine ⟨s, f, ?_, ?_⟩
  · intro n
    refine continuous_def.mpr fun V hv => ?_
    have e : f n ⁻¹' V = Subtype.val ⁻¹' {p | ∃ x ∈ F p, x ∈ U n ∩ V} := by
      ext p
      constructor
      · exact fun h => ⟨f n p, (hf n p).1, (hf n p).2, h⟩
      · rintro ⟨x, hx, hxu, hxv⟩
        change f n p ∈ V
        exact ((hs n p).unique ⟨hx, hxu⟩ (hf n p)) ▸ hxv
    rw [e]
    exact (ho _ ((hu n).inter hv)).preimage continuous_subtypeVal
  · intro p x hx
    obtain ⟨n, hx', he⟩ := hc p x hx
    let v : s n := ⟨p, x, ⟨hx, hx'⟩, fun y hy => he y hy.1 hy.2⟩
    exact ⟨n, v, rfl, he _ (hf n v).1 (hf n v).2⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_015

-- Source: TbeOp0449/Space.lean
section _Consolidated_016

/-!
# Two families of sheets with common ultrafilter limits

At each label we identify the limits along every free ultrafilter of the two
sequences of sheet points. The offset allows finitely many leading sheets to
sit outside this alignment. The topology is induced by real functions with the
stated limits and continuous restrictions to the sheets.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449


/-- A free ultrafilter on the natural numbers. -/
abbrev Free := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ atTop}

/-- A label with the topology of its graph. -/
abbrev Sheet (d : Bool → R → R) (b : Bool) := ↥(range (atGraph d b))

/-- Two sequences of sheets and one common remainder. -/
inductive Sky (d : Bool → R → R) (δ : Bool → ℕ)
| /-- A point on the indicated sheet. -/ node (b : Bool) (n : ℕ) (r : R)
| /-- The common limit over the given label. -/ roof (u : Free) (r : R)

namespace Sky

variable {d : Bool → R → R} {δ : Bool → ℕ}

/-- Inclusion of the indicated sheet. -/
def sheet (δ : Bool → ℕ) (b : Bool) (n : ℕ) (x : Sheet d b) : Sky d δ :=
  node b n x.val.1

/-- Sheet points in a single branch after the initial offset. -/
def seq (δ : Bool → ℕ) (b : Bool) (r : R) (n : ℕ) : Sky d δ := node b (n + δ b) r

/-- Defining properties of the real functions used to generate the topology. -/
def Good (f : Sky d δ → ℝ) : Prop :=
  (∀ b n, Continuous (f ∘ sheet δ b n)) ∧
    ∀ b r (u : Free), Tendsto (f ∘ seq δ b r) (u.val : Filter ℕ) (𝓝 (f (roof u r)))

/-- Evaluation on the defining tests. -/
def eval (x : Sky d δ) (f : {f : Sky d δ → ℝ // Good f}) : ℝ := f.val x

instance : TopologicalSpace (Sky d δ) := induced eval inferInstance

theorem Good.cont {f : Sky d δ → ℝ} (h : Good f) : Continuous f :=
  (continuous_apply (⟨f, h⟩ : {f : Sky d δ → ℝ // Good f})).comp
    (continuous_induced_dom (f := eval (d := d) (δ := δ)))

theorem continuous_sheet (b n) : Continuous (sheet (d := d) δ b n) :=
  continuous_induced_rng.mpr (continuous_pi fun f => f.property.1 b n)

theorem tendsto_seq (b r) (u : Free) :
    Tendsto (seq (d := d) δ b r) (u.val : Filter ℕ) (𝓝 (roof u r)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact fun f => f.property.2 b r u

theorem good_iff {f : Sky d δ → ℝ} : Good f ↔ Continuous f :=
  ⟨Good.cont, fun h => ⟨fun _ _ => h.comp (continuous_sheet ..),
    fun b r u => (h.tendsto _).comp (tendsto_seq b r u)⟩⟩

theorem test_continuous {X : Type} [TopologicalSpace X] {g : X → Sky d δ}
    (h : ∀ f : Sky d δ → ℝ, Continuous f → Continuous (f ∘ g)) : Continuous g :=
  continuous_induced_rng.mpr (continuous_pi fun f => h f.val f.property.cont)

/-- Label of a point, also defined on the remainder. -/
def label : Sky d δ → R
  | node _ _ r | roof _ r => r

theorem continuous_label : Continuous (label : Sky d δ → R) := by
  refine IsEmbedding.subtypeVal.continuous_iff.mpr (Good.cont ⟨fun _ _ => ?_, ?_⟩)
  · exact continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  · exact fun _ _ _ => tendsto_const_nhds

/-- Projection to the Stone–Čech compactification of the indices. -/
def index : Sky d δ → Ultrafilter ℕ
  | node b n _ => pure (n - δ b)
  | roof u _ => u.val

theorem continuous_index : Continuous (index : Sky d δ → Ultrafilter ℕ) := by
  let g (x : Ultrafilter ℕ) (f : C(Ultrafilter ℕ, ℝ)) := f x
  have he : Injective g := by
    intro x y h
    by_contra hne
    obtain ⟨f, hf, hf', -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (disjoint_singleton.mpr hne)
    exact zero_ne_one ((hf rfl).symm.trans ((congrFun h f).trans (hf' rfl)))
  have hg : Continuous g := continuous_pi fun f => f.continuous
  refine (hg.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun f => Good.cont ⟨fun c m =>
      (continuous_const (y := f (pure (m - δ c)))), ?_⟩)
  intro b r u
  simpa [index, g, seq, comp_def] using (f.continuous.tendsto _).comp
    (Ultrafilter.tendsto_pure_self u.val)

/-- A test on a single sheet, extended by zero. -/
def tile (b : Bool) (n : ℕ) (F : Z → ℝ) : Sky d δ → ℝ
  | node c m r => if c = b ∧ m = n then F (atGraph d c r) else 0
  | roof _ _ => 0

theorem continuous_tile (b n) {F : Z → ℝ} (hF : Continuous F) :
    Continuous (tile (d := d) (δ := δ) b n F) := by
  apply Good.cont
  constructor
  · intro c m
    have he (x : Sheet d c) : atGraph d c x.val.1 = x.val := by
      obtain ⟨x, r, rfl⟩ := x
      rfl
    by_cases h : c = b ∧ m = n
    · refine (hF.comp (continuous_subtypeVal (p := (· ∈ range (atGraph d c))))).congr ?_
      intro x
      simp only [comp_apply, sheet, tile, he]
      split
      · rfl
      · contradiction
    · simpa [sheet, tile, h, comp_def] using
        (continuous_const : Continuous fun _ : Sheet d c => (0 : ℝ))
  · intro c r u
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(eventually_gt_atTop n).filter_mono u.property] with m hm
    simp only [comp_apply, tile, seq, show m + δ c ≠ n by omega, and_false, ↓reduceIte]

theorem graph_of_sheet (b n) (x : Sheet d b) :
    atGraph d b (label (sheet δ b n x)) = x.val := by
  obtain ⟨x, r, rfl⟩ := x
  rfl

theorem isEmbedding_sheet (b n) : IsEmbedding (sheet (d := d) δ b n) := by
  let g (x : Sky d δ) := (label x, tile b n (fun z => z.2.val) x)
  have hg : Continuous g := continuous_label.prodMk (continuous_tile b n
    (continuous_subtypeVal.comp continuous_snd))
  have hv : g ∘ sheet δ b n = fun x : Sheet d b => (x.val.1, x.val.2.val) := by
    funext x
    obtain ⟨x, r, rfl⟩ := x
    simp only [label, tile, atGraph, comp_apply, sheet, and_self, ↓reduceIte, g]
  refine IsEmbedding.of_comp (continuous_sheet b n) hg ?_
  rw [hv]
  exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

private theorem injective_eval : Injective (eval : Sky d δ → _) := by
  intro x y h
  have eq (f : Sky d δ → ℝ) (hf : Continuous f) : f x = f y := congrFun h ⟨f, good_iff.mpr hf⟩
  have hl : label x = label y := Subtype.ext (eq _ (continuous_subtypeVal.comp continuous_label))
  cases x with
  | node b n r =>
    have he := eq _ (continuous_tile b n (continuous_const (y := (1 : ℝ))))
    cases y with
    | node c m t =>
      have hm : c = b ∧ m = n := by by_contra hn; simp only [tile, and_self, ↓reduceIte, hn,
          one_ne_zero] at he
      change r = t at hl
      rw [hm.1, hm.2, hl]
    | roof u t => simp only [tile, and_self, ↓reduceIte, one_ne_zero] at he
  | roof u r =>
    cases y with
    | node c m t =>
      have he := eq _ (continuous_tile c m (continuous_const (y := (1 : ℝ))))
      simp only [tile, and_self, ↓reduceIte, zero_ne_one] at he
    | roof v t =>
      have hu : u.val = v.val := by
        by_contra hne
        obtain ⟨f, hf, hf', -⟩ := exists_continuous_zero_one_of_isClosed
          (isClosed_singleton (x := u.val)) (isClosed_singleton (x := v.val))
          (disjoint_singleton.mpr hne)
        exact zero_ne_one ((hf rfl).symm.trans
          ((eq _ (f.continuous.comp continuous_index)).trans (hf' rfl)))
      exact congrArg₂ roof (Subtype.ext hu) hl

instance : T35Space (Sky d δ) := (IsEmbedding.induced injective_eval).t35Space

end Sky

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_016

-- Source: TbeOp0644/Dual.lean
section _Consolidated_017

/-!
# Testing compact sets in the weak dual

One point may be chosen arbitrarily in each block. Arbitrary real sequences supported
on this selection give continuous functions. A Baire category argument shows that a
compact set of functionals vanishes on all singletons from sufficiently late blocks.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section
noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0644

open Filter Set Topology OpenProblems OpenProblems.TkachukCpVol4

open Pt

variable {X : Type} [TopologicalSpace X]

/-- Evaluation of a dual element. -/
abbrev ev (L : LpSpace X) (f : CpSpace X) : ℝ := L.val.val f

theorem continuous_ev (f : CpSpace X) : Continuous (fun L : LpSpace X => ev L f) :=
  (continuous_apply f).comp (continuous_subtypeVal.comp continuous_subtypeVal)

theorem continuous_at_point (x : X) : Continuous (fun f : CpSpace X => f.val x) :=
  (continuous_apply x).comp continuous_subtypeVal

theorem continuous_into_dual {Y : Type} [TopologicalSpace Y] {u : Y → LpSpace X}
    (hu : ∀ f, Continuous (fun y => ev (u y) f)) : Continuous u :=
  continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi hu))

theorem tendsto_into_dual {u : ℕ → LpSpace X} {L : LpSpace X}
    (hu : ∀ f, Tendsto (fun n => ev (u n) f) atTop (𝓝 (ev L f))) :
    Tendsto u atTop (𝓝 L) :=
  tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr hu))

theorem dual_ext {L M : LpSpace X} (h : ∀ f, ev L f = ev M f) : L = M :=
  Subtype.ext (Subtype.ext (funext h))

/-- A constant in the pointwise function space. -/
def const (r : ℝ) : CpSpace X := ⟨fun _ => r, continuous_const⟩

/-- Addition and scalar multiplication in a single operation. -/
def step (f : CpSpace X) (r : ℝ) (g : CpSpace X) : CpSpace X :=
  ⟨fun x => f.val x + r * g.val x, f.property.add (continuous_const.mul g.property)⟩

theorem ev_step (L : LpSpace X) (f : CpSpace X) (r : ℝ) (g : CpSpace X) :
    ev L (step f r g) = ev L f + r * ev L g :=
  (L.property.1 f ⟨_, continuous_const.mul g.property⟩).trans
    (congrArg (ev L f + ·) (L.property.2 r g))

variable {B : Type}

open Classical in
/-- The indicator of a single isolated point, or zero for the distinguished point. -/
def spike (x : Pt B) : CpSpace (Pt B) :=
  if hx : x = tip then const 0 else
    ⟨({x} : Set (Pt B)).indicator (fun _ => 1), (show IsClopen {x} from
      ⟨isClosed_singleton, isolated hx⟩).continuous_indicator continuous_const⟩

@[simp] theorem spike_tip : spike (tip : Pt B) = const 0 := by simp only [spike, ↓reduceDIte]

theorem spike_self {x : Pt B} (h : x ≠ tip) : (spike x).val x = 1 := by
  simp only [spike, h, ↓reduceDIte, mem_singleton_iff, indicator_of_mem]

theorem spike_other {x y : Pt B} (h : x ≠ y) : (spike x).val y = 0 := by
  by_cases hx : x = tip
  · simp only [hx, spike_tip, const]
  · simp only [spike, hx, ↓reduceDIte, mem_singleton_iff, h.symm, not_false_eq_true,
      indicator_of_notMem]

/-- Prescribing arbitrary values on a transversal is continuous. -/
def onSelection (s : ∀ n, Grid n) (a : ℕ → ℝ) : CpSpace (Pt Empty) := by
  let f : Pt Empty → ℝ
    | tip => 0
    | cell n q => if q = s n then a n else 0
    | extra b => b.elim
  refine ⟨f, continuous_def.mpr fun U _ => pt_open.mpr fun h =>
    ⟨⟨1, Eventually.of_forall fun n => ⟨{s n}, by simp, ?_⟩⟩, ?_⟩⟩
  · intro q hq
    change (if q = s n then a n else 0) ∈ U
    rw [ite_eq_right (show q ≠ s n by simpa only [ne_eq, Finset.mem_singleton] using hq)]
    exact h
  · exact Eventually.of_forall fun b => b.elim

private theorem continuous_onSelection (s : ∀ n, Grid n) : Continuous (onSelection s) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  cases x with
  | tip => exact continuous_const
  | extra b => exact b.elim
  | cell n q =>
    change Continuous (fun a : ℕ → ℝ => if q = s n then a n else 0)
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

/-- A compact family is bounded at each function. -/
theorem eventually_bounded {H : Set (LpSpace X)} (hH : IsCompact H) (f : CpSpace X) :
    ∀ᶠ k : ℕ in atTop, ∀ L ∈ H, |ev L f| ≤ (k : ℝ) := by
  obtain ⟨r, hr⟩ := hH.bddAbove_image (continuous_ev f).abs.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop n] with k hk L hL
  exact (hr (mem_image_of_mem _ hL)).trans (hn.le.trans (by exact_mod_cast hk))

private theorem selection_vanishes {H : Set (LpSpace (Pt Empty))} (hH : IsCompact H)
    (s : ∀ n, Grid n) :
    ∀ᶠ n in atTop, ∀ L ∈ H, ev L (spike (cell n (s n))) = 0 := by
  let A (k : ℕ) := ⋂ L ∈ H, {a | ev L (onSelection s a) ≤ (k : ℝ)}
  have hclosed (k : ℕ) : IsClosed (A k) :=
    isClosed_biInter fun L _ =>
      isClosed_le (L.val.property.comp (continuous_onSelection s)) continuous_const
  have hcover : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨k, hk⟩ := (eventually_bounded hH (onSelection s a)).exists
    exact mem_iUnion.mpr ⟨k, mem_iInter₂.mpr fun L hL => (le_abs_self _).trans (hk L hL)⟩
  obtain ⟨k, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let b (n : ℕ) (r : ℝ) (j : ℕ) := if j = n then a j + r else a j
  have hb : ∀ᶠ n in atTop, ∀ r, b n r ∈ A k := by
    by_contra h
    have hx (n : ℕ) : ∃ r, (∀ t, b n t ∈ A k) ∨ b n r ∉ A k := by
      by_cases ht : ∀ t, b n t ∈ A k
      · exact ⟨0, Or.inl ht⟩
      push Not at ht
      obtain ⟨t, ht⟩ := ht
      exact ⟨t, Or.inr ht⟩
    choose r hr using hx
    have ht : Tendsto (fun n => b n (r n)) atTop (𝓝 a) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_gt_atTop j] with n hn
      exact ite_eq_right hn.ne
    apply h
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp ha)] with n hn
    exact (hr n).resolve_right (not_not.mpr hn)
  have hstep (n : ℕ) (r : ℝ) :
      onSelection s (b n r) = step (onSelection s a) r (spike (cell n (s n))) := by
    apply Subtype.ext
    funext x
    change (onSelection s (b n r)).val x =
      (onSelection s a).val x + r * (spike (cell n (s n))).val x
    cases x with
    | tip => simp only [onSelection, ne_eq, reduceCtorEq, not_false_eq_true, spike_other, mul_zero,
        add_zero]
    | extra i => exact i.elim
    | cell j q =>
      by_cases h : j = n
      · subst j
        by_cases hq : q = s n
        · subst q
          simp only [onSelection, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, spike_self,
              mul_one, b]
        · simp only [onSelection, hq, ↓reduceIte, ne_eq, cell.injEq, heq_eq_eq, Ne.symm hq,
            and_false, not_false_eq_true, spike_other, mul_zero, add_zero, b]
      · simp only [onSelection, h, ↓reduceIte, ne_eq, cell.injEq, Ne.symm h, false_and,
          not_false_eq_true, spike_other, mul_zero, add_zero, b]
  filter_upwards [hb] with n hn L hL
  by_contra hz
  let r := ((k : ℝ) + 1 - ev L (onSelection s a)) / ev L (spike (cell n (s n)))
  have hle : ev L (onSelection s (b n r)) ≤ (k : ℝ) := mem_iInter₂.mp (hn r) L hL
  rw [hstep, ev_step, show r * ev L (spike (cell n (s n))) =
    (k : ℝ) + 1 - ev L (onSelection s a) from div_mul_cancel₀ _ hz] at hle
  linarith

/-- The supports of all members of a compact family use only finitely many blocks. -/
theorem block_vanishes {H : Set (LpSpace (Pt Empty))} (hH : IsCompact H) :
    ∀ᶠ n in atTop, ∀ q, ∀ L ∈ H, ev L (spike (cell n q)) = 0 := by
  classical
  let P (n : ℕ) (q : Grid n) := ∀ L ∈ H, ev L (spike (cell n q)) = 0
  have h (n : ℕ) : ∃ q, P n q → ∀ p, P n p := by
    by_cases hp : ∀ p, P n p
    · exact ⟨default, fun _ => hp⟩
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    exact ⟨p, fun h => False.elim (hp h)⟩
  choose s hs using h
  exact (selection_vanishes hH s).mono fun n hn => hs n hn

end TopologyByExample.OpenProblems.Solutions.TbeOp0644

end
end
end _Consolidated_017

-- Source: TbeOp0449/Support.lean
section _Consolidated_018

/-!
# Finite support for rows of continuous linear maps on pointwise function spaces

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

open TbeOp3216 BoundedContinuousFunction TopologyByExample.CpLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X]

private theorem basisFor (s : Finset X) [DecidableEq X] :
    ∃ g : X → C(X, ℝ), ∀ i, ∀ j ∈ s, g i j = if j = i then 1 else 0 := by
  have aux (i : X) := CompletelyRegularSpace.completely_regular i
    (↑(s.erase i) : Set X) (s.erase i).finite_toSet.isClosed (by simp)
  choose u hu hu0 hu1 using aux
  refine ⟨fun i => ⟨fun x => 1 - (u i x : ℝ), continuous_const.sub (hu i).subtypeVal⟩,
    fun i j hj => ?_⟩
  change 1 - (u i j : ℝ) = _
  by_cases h : j = i
  · simp only [h, hu0, Icc.coe_zero, sub_zero, ↓reduceIte]
  · have hh : u i j = 1 := hu1 i (show j ∈ (↑(s.erase i) : Set X) by simp [h, hj])
    simp only [hh, Icc.coe_one, sub_self, h, ↓reduceIte]

omit [T35Space X] in
private theorem interpolate (s : Finset X) [DecidableEq X] (g : X → C(X, ℝ))
    (hg : ∀ i, ∀ j ∈ s, g i j = if j = i then 1 else 0) (r : X → ℝ) (j : X)
    (hj : j ∈ s) : (∑ i ∈ s, r i • g i : C(X, ℝ)) j = r j := by
  rw [ContinuousMap.sum_apply, Finset.sum_eq_single_of_mem j hj]
  · simp only [ContinuousMap.coe_smul, Pi.smul_apply, hg j j hj, ↓reduceIte, smul_eq_mul, mul_one]
  · intro i _ hij
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, hg i j hj, Ne.symm hij, ↓reduceIte,
        smul_eq_mul, mul_zero]

/-- A row of a continuous linear map in the pointwise topology depends on finitely many
coordinates. Scaling converts a local bound to exact equality. -/
theorem has_rows (T : CpSpace X → CpSpace Y) (ht : Continuous T) (hl : IsLinearCp T) :
    ∃ a : Y → X →₀ ℝ, ∀ (f : CpSpace X) (y : Y),
      (T f).val y = ∑ x ∈ (a y).support, a y x * f.val x := by
  classical
  suffices ∀ y, ∃ b : X →₀ ℝ, ∀ f : CpSpace X,
      (T f).val y = ∑ x ∈ b.support, b x * f.val x by
    choose a ha using this
    exact ⟨a, fun f y => ha y f⟩
  intro y
  obtain ⟨s, δ, hδ, hs⟩ := hl.isPointwiseUniformContinuous ht {y} 1 zero_lt_one
  have eq (f g : CpSpace X) (hfg : ∀ j ∈ s, f.val j = g.val j) :
      (T f).val y = (T g).val y := by
    by_contra h
    let c := ((T f).val y - (T g).val y)⁻¹
    have hb := hs (linSmul c f) (linSmul c g)
      (fun j hj => by simpa [linSmul, hfg j hj] using hδ) y (by simp)
    rw [hl.2 c f, hl.2 c g, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr h), abs_one] at hb
    exact lt_irrefl _ hb
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (T ⟨f, f.continuous⟩).val y
      map_add' := fun f g => hl.1 ⟨f, f.continuous⟩ ⟨g, g.continuous⟩ y
      map_smul' := fun c f => hl.2 c ⟨f, f.continuous⟩ y }
  obtain ⟨g, hg⟩ := basisFor s
  let b := Finsupp.onFinset s (fun x => if x ∈ s then L (g x) else 0)
    (fun i hi => by by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hi)
  refine ⟨b, fun f => ?_⟩
  let v : C(X, ℝ) := ∑ i ∈ s, f.val i • g i
  calc
    _ = L v := eq f ⟨v, v.continuous⟩ fun j hj => (interpolate s g hg f.val j hj).symm
    _ = ∑ x ∈ s, b x * f.val x := by
      rw [show v = ∑ i ∈ s, f.val i • g i from rfl, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp only [map_smul, smul_eq_mul,
          Finsupp.onFinset_apply, hi, ↓reduceIte, mul_comm, b]
    _ = _ := (b.sum_of_support_subset Finsupp.support_onFinset_subset
      (fun x c => c * f.val x) (by simp only [zero_mul, implies_true])).symm

private theorem signTest (b : X →₀ ℝ) : ∃ v : X →ᵇ ℝ, ‖v‖ ≤ 1 ∧
    ∀ x ∈ b.support, b x * v x = |b x| := by
  classical
  obtain ⟨g, hg⟩ := basisFor b.support
  let r (x : X) : ℝ := if 0 ≤ b x then 1 else -1
  let v : C(X, ℝ) := ∑ i ∈ b.support, r i • g i
  let w : C(X, ℝ) := ⟨fun x => max (-1) (min 1 (v x)),
    continuous_const.max (continuous_const.min v.continuous)⟩
  have h (x : X) : |w x| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let u := mkOfBound w 2 (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [h x, h y]))
  refine ⟨u, (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun x => ?_), fun x hx => ?_⟩
  · rw [Real.norm_eq_abs]
    exact h x
  · change b x * max (-1) (min 1 (v x)) = _
    have hv : v x = r x := interpolate _ _ hg _ x hx
    by_cases hp : 0 ≤ b x
    · norm_num [hv, r, hp, abs_of_nonneg hp]
    · norm_num [hv, r, hp, abs_of_neg (lt_of_not_ge hp)]

/-- On a functionally bounded family of points, the row norms are uniformly bounded.
Apply uniform boundedness to the Banach space of bounded continuous functions, then
test each row against a continuous function interpolating its signs. -/
theorem rows_bound (T : CpSpace X → CpSpace Y) (a : Y → X →₀ ℝ)
    (ha : ∀ (f : CpSpace X) y, (T f).val y = ∑ x ∈ (a y).support, a y x * f.val x)
    {ι : Type} (u : ι → Y) (hu : ∀ f : CpSpace Y, ∃ C : ℝ, ∀ i, |f.val (u i)| ≤ C) :
    ∃ C : ℝ, ∀ i, ∑ x ∈ (a (u i)).support, |a (u i) x| ≤ C := by
  let G : ι → (X →ᵇ ℝ) →L[ℝ] ℝ := fun i =>
    ∑ x ∈ (a (u i)).support, a (u i) x • BoundedContinuousFunction.evalCLM ℝ x
  have hG (i : ι) (v : X →ᵇ ℝ) :
      G i v = ∑ x ∈ (a (u i)).support, a (u i) x * v x := by
    unfold G
    rw [sum_apply]
    rfl
  have hb (v : X →ᵇ ℝ) : ∃ C : ℝ, ∀ i, ‖G i v‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu (T ⟨v, v.continuous⟩)
    refine ⟨C, fun i => ?_⟩
    have h := hC i
    rw [ha ⟨v, v.continuous⟩ (u i)] at h
    rw [Real.norm_eq_abs, hG]
    exact h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := G) hb
  refine ⟨C, fun i => ?_⟩
  obtain ⟨v, hv, he⟩ := signTest (a (u i))
  calc
    _ = G i v := by rw [hG]; exact Finset.sum_congr rfl fun x hx => (he x hx).symm
    _ ≤ ‖G i v‖ := le_abs_self _
    _ ≤ ‖G i‖ * ‖v‖ := (G i).le_opNorm _
    _ ≤ ‖G i‖ := mul_le_of_le_one_right (norm_nonneg _) hv
    _ ≤ C := hC i

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_018

-- Source: TbeOp0646/Local.lean
section _Consolidated_019

/-!
# Off-diagonal matches for two copies of a pointwise function space

In a linear homeomorphism between the function spaces of a compact metric space and
its double, the two output readings at each point must use some input coordinate away
from that point whose inverse reading in turn uses at least one of those two outputs.
The countable labels for finite controls then give an injection of a nonempty open set
into its complement by Baire category.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section

open Set Function TopologicalSpace
open TopologyByExample.OpenProblems.TkachukCpVol4
open TopologyByExample.OpenProblems.Solutions.CpIntervalSquare
open TopologyByExample.OpenProblems.Solutions.TbeOp3216 TopologyByExample.CpLinear

namespace TopologyByExample.OpenProblems.Op0646

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem labelled_control [T35Space X] [SeparableSpace C(X, ℝ)]
    {H : CpSpace X → CpSpace Y} (hH : Continuous H) (hl : IsLinearCp H) (y : Y) :
    ∃ S : Finset X, (∀ f : CpSpace X, (∀ t ∈ S, f.val t = 0) → (H f).val y = 0) ∧
      ∀ t ∈ S, ∃ c, pivot H c (y, t) := by
  obtain ⟨k, S, hc, hp⟩ := forward H hH linZero (by rw [hl.map_zero]; exact fun _ ↦ rfl) y
  refine ⟨S, fun f hf ↦ ?_, hp⟩
  by_contra h
  have hb := hc (linSmul (2 / (H f).val y) f) fun t ht ↦ by
    simp only [linSmul, linZero, hf t ht, mul_zero, dist_self]
    positivity
  rw [hl.2 (2 / (H f).val y) f, div_mul_cancel₀ _ h] at hb
  norm_num at hb

private theorem indicator [T35Space Y] {A : Set Y} (hA : A.Finite) (y : Y) :
    ∃ f : CpSpace Y, f.val y = 1 ∧ ∀ z ∈ A, z ≠ y → f.val z = 0 := by
  obtain ⟨v, hv, h0, h1⟩ := CompletelyRegularSpace.completely_regular_isOpen y (A \ {y})ᶜ
    (hA.sdiff.isClosed.isOpen_compl) (by simp)
  refine ⟨⟨fun z ↦ 1 - (v z).val, continuous_const.sub (continuous_subtypeVal.comp hv)⟩,
    by simp only [h0, Icc.coe_zero, sub_zero], fun z hz hzy ↦ ?_⟩
  have hz' : v z = 1 := h1 (by rw [compl_compl]; exact ⟨hz, hzy⟩)
  simp only [hz', Icc.coe_one, sub_self]

/-- Two independent readings cannot both factor through one real number. -/
private theorem two_readings {e : CpSpace X ≃ₜ CpSpace Y} (hl : IsLinearCp e)
    (x : X) {a b : Y} {u v : CpSpace X}
    (hua : (e u).val a = 1) (hub : (e u).val b = 0) (hvb : (e v).val b = 1)
    (S : Finset X) (hu : ∀ t ∈ S, t ≠ x → u.val t = 0)
    (hv : ∀ t ∈ S, t ≠ x → v.val t = 0)
    (h : ∀ f : CpSpace X, (∀ t ∈ S, f.val t = 0) → (e f).val a = 0 ∧ (e f).val b = 0) :
    False := by
  classical
  have hux : u.val x ≠ 0 := by
    intro hx
    exact one_ne_zero (hua.symm.trans (h u fun t ht ↦
      if htx : t = x then htx.symm ▸ hx else hu t ht htx).1)
  have h0 := (h (linSub v (linSmul (v.val x / u.val x) u)) fun t ht ↦ by
    by_cases heq : t = x
    · subst t
      simp only [linSub, linSmul, div_mul_cancel₀ _ hux, sub_self]
    · simp only [linSub, linSmul, hv t ht heq, hu t ht heq, mul_zero, sub_self]).2
  rw [hl.map_sub v (linSmul (v.val x / u.val x) u), hl.2 (v.val x / u.val x) u, hub, hvb,
    mul_zero, sub_zero] at h0
  exact one_ne_zero h0

private theorem off_diagonal [T35Space X] [T35Space Y]
    [SeparableSpace C(X, ℝ)] [SeparableSpace C(Y, ℝ)]
    {e : CpSpace X ≃ₜ CpSpace Y} (hl : IsLinearCp e)
    (x : X) (y : Bool → Y) (hne : y false ≠ y true) :
    ∃ (i j : Bool) (t : X) (c d : Code), x ≠ t ∧
      pivot e c (y i, t) ∧ pivot e.symm d (t, y j) := by
  classical
  have hl' : IsLinearCp e.symm := IsLinearCp.symm (e := e.toEquiv) hl
  choose F hF pF using fun i ↦ labelled_control e.continuous hl (y i)
  choose B hB pB using labelled_control e.symm.continuous hl'
  let S := F false ∪ F true
  let A := ⋃ t ∈ (S : Set X), (B t : Set Y)
  have hA : A.Finite := S.finite_toSet.biUnion fun t _ ↦ (B t).finite_toSet
  obtain ⟨f, hf, hf'⟩ := indicator (hA.insert (y true)) (y false)
  obtain ⟨g, hg, hg'⟩ := indicator hA (y true)
  by_contra! hbad
  have miss (t : X) (ht : t ∈ S) (htx : t ≠ x) (j : Bool) : y j ∉ B t := by
    intro hy
    obtain ⟨d, hd⟩ := pB t (y j) hy
    have hi : ∃ i, t ∈ F i := by
      rcases Finset.mem_union.mp ht with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨i, hi⟩ := hi
    obtain ⟨c, hc⟩ := pF i t hi
    exact hbad i j t c d htx.symm hc hd
  apply two_readings hl x (u := e.symm f) (v := e.symm g) (a := y false) (b := y true)
    (by rwa [e.apply_symm_apply]) (by rw [e.apply_symm_apply]; exact hf' _ (mem_insert ..) hne.symm)
    (by rwa [e.apply_symm_apply]) S
  · intro t ht htx
    apply hB
    intro z hz
    exact hf' z (mem_insert_of_mem _ (mem_biUnion ht hz))
      (fun he ↦ miss t ht htx false (he ▸ hz))
  · intro t ht htx
    apply hB
    intro z hz
    exact hg' z (mem_biUnion ht hz) (fun he ↦ miss t ht htx true (he ▸ hz))
  · intro w hw
    exact ⟨hF false w fun t ht ↦ hw t (Finset.mem_union_left _ ht),
      hF true w fun t ht ↦ hw t (Finset.mem_union_right _ ht)⟩

private theorem move_open [T2Space X] {U : Set X} (hU : IsOpen U)
    (f : U → X) (hc : Continuous f) (hi : Injective f) (p : U) (hp : p.val ≠ f p) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∃ g : V → X, Continuous g ∧ Injective g ∧ ∀ x, g x ∉ V := by
  obtain ⟨A, B, ho, ho', ha, hb, hd⟩ := t2_separation hp
  let V := A ∩ Subtype.val '' (f ⁻¹' B)
  have hs : V ⊆ U := fun x hx ↦ by
    obtain ⟨t, _, ht⟩ := hx.2
    exact ht ▸ t.property
  refine ⟨V, ho.inter (hU.isOpenMap_subtypeVal _ (ho'.preimage hc)),
    ⟨p, ha, p, hb, rfl⟩, f ∘ Set.inclusion hs, hc.comp (continuous_inclusion hs),
    hi.comp (Set.inclusion_injective hs), fun x hx ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := x.property.2
  have hux : u = Set.inclusion hs x := Subtype.ext he
  subst u
  exact Set.disjoint_left.mp hd hx.1 hu

private theorem open_injection [CompactSpace X] [T2Space X] [Nonempty X]
    {ι : Type} [Countable ι] (R : ι → Set (X × X)) (hc : ∀ i, IsClosed (R i))
    (hf : ∀ i, InjOn Prod.fst (R i)) (hs : ∀ i, InjOn Prod.snd (R i))
    (hne : ∀ i, ∀ p ∈ R i, p.1 ≠ p.2)
    (hcov : ∀ x : X, ∃ i t, (x, t) ∈ R i) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∃ g : V → X, Continuous g ∧ Injective g ∧ ∀ x, g x ∉ V := by
  have hclosed (i : ι) : IsClosed (Prod.fst '' R i) :=
    ((hc i).isCompact.image continuous_fst).isClosed
  have hcover : ⋃ i, Prod.fst '' R i = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, t, ht⟩ := hcov x
    exact mem_iUnion.mpr ⟨i, (x, t), ht, rfl⟩
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let U := interior (Prod.fst '' R i)
  let π (p : R i) := p.val.1
  have hcπ : Continuous π := continuous_fst.comp continuous_subtypeVal
  have hiπ : Injective π := fun p q h ↦ Subtype.ext (hf i p.property q.property h)
  have : CompactSpace (R i) := isCompact_iff_compactSpace.mp (hc i).isCompact
  have hex (z : U) : ∃ p : R i, π p = z.val := by
    obtain ⟨p, hp, he⟩ := interior_subset z.property
    exact ⟨⟨p, hp⟩, he⟩
  choose g hg using hex
  have hcg : Continuous g := by
    apply (hcπ.isClosedEmbedding hiπ).isEmbedding.continuous_iff.mpr
    rw [show π ∘ g = Subtype.val from funext hg]
    exact continuous_subtypeVal
  refine move_open (U := U) isOpen_interior (fun z ↦ (g z).val.2)
    (continuous_snd.comp (continuous_subtypeVal.comp hcg)) ?_ ⟨x, hx⟩ ?_
  · intro z w h
    have hgw : g z = g w := Subtype.ext (hs i (g z).property (g w).property h)
    exact Subtype.ext ((hg z).symm.trans ((congrArg π hgw).trans (hg w)))
  · let z : U := ⟨x, hx⟩
    exact fun h ↦ hne i _ (g z).property ((hg z).trans h)

/-- Two pointwise distinct continuous injections into a linearly equivalent space
force an open set to admit a continuous injection into its own complement. -/
theorem injection_of_equiv [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [T35Space Y] [SeparableSpace C(Y, ℝ)]
    (s : Bool → X → Y) (hc : ∀ i, Continuous (s i)) (hi : ∀ i, Injective (s i))
    (hd : ∀ x, s false x ≠ s true x) (he : AreLEquivalent X Y) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∃ g : V → X, Continuous g ∧ Injective g ∧ ∀ x, g x ∉ V := by
  obtain ⟨e, hl⟩ := he
  let := metrizableSpaceMetric X
  let R (j : Bool × Bool × Code × Code × ℕ) : Set (X × X) :=
    {p | pivot e j.2.2.1 (s j.1 p.1, p.2)} ∩
    {p | pivot e.symm j.2.2.2.1 (p.2, s j.2.1 p.1)} ∩
    {p | 1 / ((j.2.2.2.2 : ℝ) + 1) ≤ dist p.1 p.2}
  apply open_injection R
  · intro j
    exact (((closed_pivot e j.2.2.1).preimage
      (((hc j.1).comp continuous_fst).prodMk continuous_snd)).inter
      ((closed_pivot e.symm j.2.2.2.1).preimage (continuous_snd.prodMk
        ((hc j.2.1).comp continuous_fst)))).inter
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  · rintro j ⟨x, t⟩ hx ⟨y, u⟩ hy (h : x = y)
    subst y
    exact Prod.ext rfl (unique e j.2.2.1 hx.1.1 hy.1.1)
  · rintro j ⟨x, t⟩ hx ⟨y, u⟩ hy (h : t = u)
    subst u
    exact Prod.ext (hi j.2.1 (unique e.symm j.2.2.2.1 hx.1.2 hy.1.2)) rfl
  · intro j p hp
    exact dist_pos.mp (lt_of_lt_of_le (by positivity) hp.2)
  · intro x
    obtain ⟨i, j, t, c, d, hne, h, h'⟩ := off_diagonal (e := e) hl x (fun i ↦ s i x) (hd x)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact ⟨(i, j, c, d, n), t, ⟨h, h'⟩, hn.le⟩

private theorem embedded_univ (X : Type) [TopologicalSpace X] : IsLEmbedded (univ : Set X) := by
  let i : X → ↥(univ : Set X) := fun x ↦ ⟨x, mem_univ x⟩
  have hc : Continuous i := continuous_id.subtype_mk _
  refine ⟨isClosed_univ, fun f ↦ ⟨f.val ∘ i, f.prop.comp hc⟩, ?_,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have he (x : X) : Continuous (fun f : CpSpace ↥(univ : Set X) ↦ f.val (i x)) :=
    (continuous_apply (i x)).comp continuous_subtypeVal
  exact (continuous_pi he).subtype_mk _

/-- Linear stability forces some nonempty open subspace to inject continuously into
its complement. Only the instance of stability for the whole space is needed. -/
theorem injection_of_lStable [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (h : IsLStable X) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∃ g : V → X, Continuous g ∧ Injective g ∧ ∀ x, g x ∉ V := by
  have : CompactSpace ↥(univ : Set X) := isCompact_iff_compactSpace.mp isCompact_univ
  let s : Bool → X → X ⊕ ↥(univ : Set X)
    | false => Sum.inl
    | true => fun x ↦ Sum.inr ⟨x, mem_univ x⟩
  apply injection_of_equiv s _ _ (by intro x; simp [s]) (h univ (embedded_univ X))
  · rintro (_ | _)
    · exact continuous_inl
    · exact continuous_inr.comp (continuous_id.subtype_mk _)
  · rintro (_ | _)
    · exact Sum.inl_injective
    · exact fun _ _ h ↦ congrArg Subtype.val (Sum.inr.inj h)

/-- Two slices of the product with the convergent sequence give the same obstruction. -/
theorem injection_of_sStable [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (h : IsSStable X) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∃ g : V → X, Continuous g ∧ Injective g ∧ ∀ x, g x ∉ V := by
  have : SecondCountableTopology (OnePoint ℕ) :=
    (onePointHomeomorphWithTop ℕ).isEmbedding.secondCountableTopology
  let b : Bool → OnePoint ℕ
    | false => ↑(0 : ℕ)
    | true => OnePoint.infty
  exact injection_of_equiv (fun i x ↦ (x, b i))
    (fun _ ↦ continuous_id.prodMk continuous_const)
    (fun _ _ _ h ↦ congrArg Prod.fst h)
    (fun _ h ↦ OnePoint.coe_ne_infty 0 (congrArg Prod.snd h)) h

end TopologyByExample.OpenProblems.Op0646

end
end _Consolidated_019

-- Source: TbeOp3216/Defs.lean
section _Consolidated_020

/-!
# Definitions for the transfer of `κ`-pseudocompactness along function-space maps

* `IsGKappa κ G`: `G` is the intersection of at most `κ` open sets.
* `GKappaMeets κ P`: every nonempty `G_κ`-subset of `StoneCech P` meets the image of `P`.
  For Tychonoff `P` and infinite `κ` this is equivalent to `κ`-pseudocompactness (a theorem of
  T. Retta, extending Hewitt's characterization of pseudocompactness; we prove what we use).
* `InA Φ n q K`, for a map `Φ : C_p(P) → C_p(Q)`, a point `q` of `StoneCech Q`, `n : ℕ` and a
  closed set `K ⊆ StoneCech P`: whenever the extensions of `f` and `g` differ by less than `1` on
  `K`, the extensions of `Φ f` and `Φ g` differ by at most `n` at `q`. This is the family
  `A_n(q)` of M. Krupski, *On κ-pseudocompactess and uniform homeomorphisms of function spaces*,
  arXiv:2211.13266, Section 2 (there `K` is compact; in `StoneCech P` this is the same).
* `supp Φ q`: the intersection of all `K` with `InA Φ n q K` for some `n` (Krupski's `K(y)`,
  extending Gul'ko's support).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologyByExample.OpenProblems
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

/-- `G` is a `G_κ`-set: the intersection of a family of at most `κ` open sets. -/
def IsGKappa (κ : Cardinal.{0}) {Z : Type} [TopologicalSpace Z] (G : Set Z) : Prop :=
  ∃ 𝒰 : Set (Set Z), (∀ U ∈ 𝒰, IsOpen U) ∧ #𝒰 ≤ κ ∧ G = ⋂₀ 𝒰

/-- Every nonempty `G_κ`-subset of the Stone–Čech compactification of `P` meets `P`. -/
def GKappaMeets (κ : Cardinal.{0}) (P : Type) [TopologicalSpace P] : Prop :=
  ∀ G : Set (StoneCech P), IsGKappa κ G → G.Nonempty → ∃ x : P, stoneCechUnit x ∈ G

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [PseudocompactSpace P] [PseudocompactSpace Q]

/-- Krupski's family `A_n(q)`: `K` is closed, and functions whose extensions differ by less than
`1` on `K` are sent by `Φ` to functions whose extensions differ by at most `n` at `q`. -/
def InA (Φ : CpSpace P → CpSpace Q) (n : ℕ) (q : StoneCech Q) (K : Set (StoneCech P)) : Prop :=
  IsClosed K ∧ ∀ f g : CpSpace P, (∀ x ∈ K, |ext f x - ext g x| < 1) →
    |ext (Φ f) q - ext (Φ g) q| ≤ n

/-- Krupski's family `A(q)`, the union of the `A_n(q)`. -/
def InAny (Φ : CpSpace P → CpSpace Q) (q : StoneCech Q) (K : Set (StoneCech P)) : Prop :=
  ∃ n, InA Φ n q K

/-- Krupski's support `K(q)`: the intersection of the family `A(q)`. -/
def supp (Φ : CpSpace P → CpSpace Q) (q : StoneCech Q) : Set (StoneCech P) :=
  ⋂₀ {K | InAny Φ q K}

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_020

-- Source: TbeOp0449/Rigid/Heights.lean
section _Consolidated_021

/-!
# Avoiding maps between two points over one label

The pairs of heights for which a closed relation has the required singleton
section are nowhere dense. Varying only the output height in an open set
would otherwise contradict that uniqueness.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Cardinal Topology Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

open Filter

/-- The point obtained from one of the heights over the given label. -/
def point (r : R) (z : Z) (b : Bool) : Z := (r, if b then z.2 else z.1)

private theorem cont_point (r : R) (b : Bool) : Continuous (fun z ↦ point r z b) := by
  cases b
  · exact continuous_const.prodMk continuous_fst
  exact continuous_const.prodMk continuous_snd

private def bad (r : R) (q : Code) (b : Bool) : Set Z :=
  {z | Reads q (point r z b) (point r z (!b))}

/-- A singleton output at an input excludes an open interval of outputs there. -/
private theorem thin_bad (r : R) (q : Code) (b : Bool) : IsNowhereDense (bad r q b) := by
  let g := fun z ↦ (point r z b, point r z (!b))
  have hs : closure (bad r q b) ⊆ g ⁻¹' q.val :=
    closure_minimal (fun _ h ↦ h.1) (q.property.preimage
      ((cont_point r b).prodMk (cont_point r (!b))))
  refine isNowhereDense_iff_forall_notMem_nhds.mpr ?_
  intro z hz h
  let a := (point r z (!b)).2
  let vary : R → Z := fun t ↦ if b then (t, z.2) else (z.1, t)
  have he : vary a = z := by cases b <;> rfl
  have hv : Continuous vary := by
    cases b
    · exact continuous_const.prodMk continuous_id
    exact continuous_id.prodMk continuous_const
  have hn : vary ⁻¹' closure (bad r q b) ∈ 𝓝[≠] a :=
    mem_nhdsWithin_of_mem_nhds (hv.continuousAt.preimage_mem_nhds (by rwa [he]))
  obtain ⟨t, ht, hne⟩ := Filter.nonempty_of_mem
    (inter_mem hn (self_mem_nhdsWithin (s := {a}ᶜ)))
  have he' : g (vary t) = (point r z b, (r, t)) := by cases b <;> rfl
  have hm : (point r z b, (r, t)) ∈ q.val := he' ▸ (show g (vary t) ∈ q.val from hs ht)
  exact hne (congrArg Prod.snd (hz.2 _ hm))

/-- At a fixed label, choose heights avoiding every prescribed cross value. -/
theorem choose_heights (r : R) (Q : ℕ → Code) :
    ∃ z : Z, ∀ n b, ¬ Reads (Q n) (point r z b) (point r z (!b)) := by
  let F (i : ℕ × Bool) := (closure (bad r (Q i.1) i.2))ᶜ
  have h (i) : Dense (F i) :=
    interior_eq_empty_iff_dense_compl.mp (thin_bad _ _ _)
  obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen (f := F) (fun _ ↦ isClosed_closure.isOpen_compl)
    h).nonempty
  exact ⟨z, fun n b hh ↦ mem_iInter.mp hz (n, b) (subset_closure hh)⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

end
end _Consolidated_021

-- Source: TbeOp0449/Limits.lean
section _Consolidated_022

/-!
# Limits and labels

We compare the two sequences at a fixed label and construct continuous tests
with prescribed common values on corresponding sheets.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

namespace Sky

variable {d : Bool → R → R} {δ : Bool → ℕ}

theorem seq_close {f : Sky d δ → ℝ} (hf : Continuous f) (r : R) :
    Tendsto (fun n => f (seq δ false r n) - f (seq δ true r n)) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  have ht := (good_iff.mpr hf).2
  simpa only [comp_apply, sub_self] using (ht false r ⟨u, hu⟩).sub (ht true r ⟨u, hu⟩)

theorem nodes_bound (b : Bool) (r : R) (f : CpSpace (Sky d δ)) :
    ∃ C : ℝ, ∀ n, |f.val (node b n r)| ≤ C := by
  suffices ∃ C : ℝ, ∀ᶠ n in atTop, |f.val (seq δ b r n)| ≤ C by
    obtain ⟨C, hc⟩ := this
    obtain ⟨N, hn⟩ := eventually_atTop.1 hc
    obtain ⟨D, hd⟩ := ((finite_Iio (N + δ b)).image
      (fun n => |f.val (node b n r)|)).bddAbove
    refine ⟨max C D, fun n => ?_⟩
    rcases lt_or_ge n (N + δ b) with hn' | hn'
    · exact (hd (mem_image_of_mem _ hn')).trans (le_max_right ..)
    · have he : node (d := d) (δ := δ) b n r = seq δ b r (n - δ b) := by
        unfold seq
        rw [Nat.sub_add_cancel (by omega)]
      rw [he]
      exact (hn (n - δ b) (by omega)).trans (le_max_left ..)
  by_contra! h
  have hex (n : ℕ) : ∃ m ≥ n, (n : ℝ) < |f.val (seq δ b r m)| := by
    exact frequently_atTop.1 (h n) n
  choose m hm hm' using hex
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let v : Free := ⟨Ultrafilter.map m u, by
    rw [Ultrafilter.coe_map]
    exact (tendsto_atTop_mono hm tendsto_id).mono_left (Ultrafilter.of_le _)⟩
  have ht := ((good_iff.mpr f.property).2 b r v).abs
  change Tendsto _ (Ultrafilter.map m u : Filter ℕ) _ at ht
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at ht
  obtain ⟨N,hN⟩ := exists_nat_gt |f.val (roof v r)|
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (gt_mem_nhds hN)).and
    ((eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _))).exists
  exact absurd (((Nat.cast_le.mpr hi').trans_lt (hm' i))) (not_lt_of_ge (le_of_lt hi))

theorem shared (δ : Bool → ℕ) (F : ℕ → R → ℝ) (hf : ∀ n, Continuous (F n))
    (hb : ∀ n t, |F n t| ≤ 1) :
    ∃ f : CpSpace (Sky d δ),
      (∀ b n t, f.val (node b n t) = if δ b ≤ n then F (n - δ b) t else 0) ∧
      (∀ (u : Free) t a, (∀ᶠ n in (u.val : Filter ℕ), F n t = a) → f.val (roof u t) = a) := by
  have hl (u : Free) (t : R) : ∃ a : ℝ,
      Tendsto (fun n => F n t) (u.val : Filter ℕ) (𝓝 a) := by
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).ultrafilter_le_nhds
      (Ultrafilter.map (fun n => F n t) u.val) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact Eventually.of_forall fun n => abs_le.mp (hb n t))
    exact ⟨a, by rw [Ultrafilter.coe_map] at ha; exact ha⟩
  choose a ha using hl
  let f : Sky d δ → ℝ
    | node b n t => if δ b ≤ n then F (n - δ b) t else 0
    | roof u t => a u t
  have hc : Good f := by
    constructor
    · intro b n
      by_cases h : δ b ≤ n
      · simpa [comp_def, f, sheet, h] using
          (hf (n - δ b)).comp (continuous_fst.comp
            (continuous_subtypeVal (p := (· ∈ range (atGraph d b)))))
      · simpa [comp_def, f, sheet, h] using
          (continuous_const : Continuous fun _ : Sheet d b => (0 : ℝ))
    · intro b t u
      simpa [f, seq, comp_def] using ha u t
  exact ⟨⟨f, hc.cont⟩, fun _ _ _ => rfl, fun u t _ h =>
    tendsto_nhds_unique (ha u t) (tendsto_nhds_of_eventually_eq h)⟩

private theorem isolate (r : R) :
    ∃ f : CpSpace (Sky d δ), ∀ u t, f.val (roof u t) = if t = r then 1 else 0 := by
  classical
  let F (n : ℕ) (t : R) := max 0 (1 - n * dist t r)
  have hc (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have hb (n : ℕ) (t : R) : |F n t| ≤ 1 := by
    unfold F
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) dist_nonneg))
  obtain ⟨f, -, hf⟩ := shared (d := d) δ F hc hb
  refine ⟨f, fun u t => hf u t _ ?_⟩
  split
  next h => exact Eventually.of_forall fun n => by simp only [h, dist_self, mul_zero, sub_zero,
      zero_le_one, sup_of_le_right, F]
  next h =>
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / dist t r)
    filter_upwards [(eventually_ge_atTop m).filter_mono u.property] with n hn
    exact max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ (dist_pos.mpr h)).mp
      (hm.trans_le (Nat.cast_le.mpr hn))).le)

theorem countable_roof {P : Type} [TopologicalSpace P] [SecondCountableTopology P]
    (g : P → Sky d δ) (hg : Continuous g) :
    {x ∈ range g | ∃ u r, x = roof u r}.Countable := by
  let A := {p : P | ∃ u r, g p = roof u r}
  let h : A → Sky d δ := g ∘ Subtype.val
  have hc : Continuous h := hg.comp continuous_subtypeVal
  have hl (p : A) : ∀ᶠ q in 𝓝 p, h q = h p := by
    let := StoneCechNaturals.extremallyDisconnected
    let := SequentiallyDiscreteSpace.of_extremallyDisconnected (X := Ultrafilter ℕ)
    have hi : ∀ᶠ q in 𝓝 p, index (h q) = index (h p) := by
      apply (tendsto_pure (f := index ∘ h)).mp
      refine tendsto_of_seq_tendsto fun x hx => tendsto_pure.mpr ?_
      exact SequentiallyDiscreteSpace.eventually_eq_of_tendsto _ _
        (((continuous_index.comp hc).tendsto p).comp hx)
    obtain ⟨u, r, hp⟩ : ∃ u r, h p = roof u r := p.property
    obtain ⟨f, hf⟩ := isolate (d := d) (δ := δ) r
    have ht := (f.property.comp hc).tendsto p
    have hfp : 0 < (f.val ∘ h) p := by simp only [comp_apply, hp, hf, ↓reduceIte, zero_lt_one]
    filter_upwards [hi, ht.eventually (lt_mem_nhds hfp)] with q hq hq'
    obtain ⟨v, t, hv⟩ : ∃ v t, h q = roof v t := q.property
    have hr : t = r := by by_contra hn; simp only [comp_apply, hv, hf, hn, ↓reduceIte,
        lt_self_iff_false] at hq'
    rw [hp, hv] at hq ⊢
    exact congrArg₂ roof (Subtype.ext hq) hr
  obtain ⟨s, hs, he⟩ := countable_cover_nhds (f := fun p => {q | h q = h p}) hl
  refine (hs.image h).mono ?_
  rintro x ⟨⟨p, rfl⟩, hp⟩
  have ht : (⟨p,hp⟩ : A) ∈ ⋃ p ∈ s, {q | h q = h p} := by rw [he]; trivial
  obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp ht
  exact ⟨q,hq, Eq.symm hq'⟩

end Sky

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_022

-- Source: TbeOp0449/Shift.lean
section _Consolidated_023

/-!
# Shifts of the sheets give linear extension operators

If both offsets change by the same amount after shifting the sheets,
we can shift the free ultrafilters by this amount. Truncated subtraction
is continuous as well, since only eventual agreement of indices matters.
Precomposition with the retraction gives the required extension.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Cardinal Topology Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

open Filter TkachukCpVol4

namespace Sky

variable {d : Bool → R → R} {δ ε : Bool → ℕ}

private def push (τ : ℕ → ℕ) (h : Tendsto τ atTop atTop) (u : Free) : Free :=
  ⟨Ultrafilter.map τ u.val, by
    rw [Ultrafilter.coe_map]
    exact h.mono_left u.property⟩

private def remap (σ : Bool → ℕ → ℕ) (τ : ℕ → ℕ) (h : Tendsto τ atTop atTop) :
    Sky d δ → Sky d ε
  | node b n r => node b (σ b n) r
  | roof u r => roof (push τ h u) r

private theorem continuous_remap (σ : Bool → ℕ → ℕ) (τ : ℕ → ℕ)
    (h : Tendsto τ atTop atTop)
    (he : ∀ b, ∀ᶠ n in atTop, σ b (n + δ b) = τ n + ε b) :
    Continuous (remap (d := d) (δ := δ) (ε := ε) σ τ h) := by
  apply test_continuous
  intro f hf
  obtain ⟨hs, hr⟩ := good_iff.mpr hf
  refine Good.cont ⟨fun b n ↦ hs b (σ b n), ?_⟩
  intro b r u
  have hu := hr b r (push τ h u)
  change Tendsto _ ((Ultrafilter.map τ u.val : Ultrafilter ℕ) : Filter ℕ) _ at hu
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hu
  apply hu.congr'
  filter_upwards [(he b).filter_mono u.property] with n hn
  simp only [comp_apply, seq, remap, hn]

/-- An embedding with a continuous left inverse gives a pointwise continuous
linear extension by composition. -/
private theorem embedding_of_retraction {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {i : X → Y} {p : Y → X}
    (hi : Continuous i) (hp : Continuous p) (hpi : LeftInverse p i) : HasLEmbedding X Y := by
  let φ (f : CpSpace X) : CpSpace Y := ⟨f.val ∘ p, f.property.comp hp⟩
  refine ⟨i, φ, hpi.isClosedEmbedding hp hi, ?_, ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ?_⟩
  · have hc : Continuous fun f : CpSpace X ↦ f.val := continuous_subtypeVal
    exact (continuous_pi fun y ↦ (continuous_apply (p y)).comp hc).subtype_mk
      (fun f ↦ f.property.comp hp)
  exact fun f x ↦ congrArg f.val (hpi x)

/-- An offset-compatible shift gives an l-embedding between the spaces. -/
theorem embedding (δ ε η : Bool → ℕ) (k : ℕ) (he : ∀ b, δ b + η b = k + ε b) :
    HasLEmbedding (Sky d δ) (Sky d ε) := by
  have hi := continuous_remap (d := d) (δ := δ) (ε := ε)
    (fun b n ↦ n + η b) (fun n ↦ n + k) (tendsto_add_atTop_nat k)
    (fun b ↦ Eventually.of_forall fun n ↦ by have := he b; omega)
  have hp := continuous_remap (d := d) (δ := ε) (ε := δ)
    (fun b n ↦ n - η b) (fun n ↦ n - k) (tendsto_sub_atTop_nat k)
    (fun b ↦ (eventually_ge_atTop k).mono fun n hn ↦ by have := he b; omega)
  apply embedding_of_retraction hi hp
  intro x
  cases x with
  | node b n r => simp only [remap, add_tsub_cancel_right]
  | roof u r =>
    simp only [remap]
    apply congrArg (fun v ↦ roof v r)
    apply Subtype.ext
    apply Ultrafilter.coe_injective
    simp only [push, Ultrafilter.map_map, comp_def, add_tsub_cancel_right, Ultrafilter.map_id',
        Subtype.coe_eta]

end Sky

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_023

-- Source: TbeOp0449/Thinning.lean
section _Consolidated_024

/-!
# Avoiding countably many free ultrafilters

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

open Filter Topology TopologicalSpace

/-- A sequence with every real number as a subsequential limit supplies an infinite
set missed by every member of a countable family of free ultrafilters. -/
theorem thinning (s : Set Free) (hs : s.Countable) :
    ∃ t : Set ℕ, t.Infinite ∧ ∀ u ∈ s, ∀ᶠ n in (u.val : Filter ℕ), n ∉ t := by
  classical
  let f (n : ℕ) := denseSeq ℝ n.unpair.2
  let L (u : Free) := limUnder (u.val : Filter ℕ) f
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ L '' s := by
    by_contra! h
    exact not_countable_univ ((hs.image L).mono (fun x _ => h x))
  obtain ⟨x, hx, hxr⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℝ r)
  choose k hk using hx
  let g (n : ℕ) := Nat.pair n (k n)
  have hg (n : ℕ) : n ≤ g n := Nat.left_le_pair _ _
  have hfg (n : ℕ) : f (g n) = x n := by simp only [Nat.unpair_pair, hk, f, g]
  refine ⟨range g, ?_, fun u hu => ?_⟩
  · intro hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    exact Nat.not_succ_le_self b ((hg _).trans (hb (mem_range_self (b + 1))))
  by_contra h
  have hm : ∀ᶠ n in (u.val : Filter ℕ), n ∈ range g :=
    Ultrafilter.frequently_iff_eventually.mp h
  have ht : Tendsto f (u.val : Filter ℕ) (𝓝 r) := by
    intro v hv
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hxr.eventually hv)
    let B := (Finset.range b).image g
    have ha : ∀ᶠ n in (u.val : Filter ℕ), n ∉ B :=
      (eventually_gt_atTop (B.sup id)).filter_mono u.property |>.mono fun n hn hB =>
        hn.not_ge (Finset.le_sup (f := id) hB)
    change ∀ᶠ n in (u.val : Filter ℕ), f n ∈ v
    filter_upwards [hm, ha] with n hmem hn
    obtain ⟨j, rfl⟩ := hmem
    rw [hfg]
    exact hb j (le_of_not_gt fun hj => hn (Finset.mem_image_of_mem g (Finset.mem_range.mpr hj)))
  exact hr ⟨u, hu, ht.limUnder_eq⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_024

-- Source: TbeOp0644/Hemicompact.lean
section _Consolidated_025

/-!
# A compact exhaustion of the dual of the first space

Approximate a continuous function by a constant plus a finite sum of singleton
indicators. On a compact family of dual elements, the evaluated sums stabilize
uniformly in the choice of support. Bounded coefficients then give a compact box
of parameters.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public section
noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0644

open Filter Set Topology OpenProblems OpenProblems.TkachukCpVol4

open Pt

private abbrev X := Pt Empty
private abbrev C := CpSpace X
private abbrev Lp := LpSpace X

private def approx (f : C) (F : Finset X) : C := by
  refine ⟨fun y => f.val tip + ∑ x ∈ F, (f.val x - f.val tip) * (spike x).val y, ?_⟩
  exact continuous_const.add
    (continuous_finsetSum F fun x _ => continuous_const.mul (spike x).property)

private theorem approx_tendsto (f : C) : Tendsto (approx f) atTop (𝓝 f) := by
  classical
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro y
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({y} : Finset X)] with F hF
  have hy : y ∈ F := hF (by simp only [Finset.mem_singleton])
  unfold approx
  dsimp only
  rw [Finset.sum_eq_single_of_mem y hy (fun x _ h => by rw [spike_other h, mul_zero])]
  by_cases h : y = tip
  · simp only [h, sub_self, spike_tip, zero_mul, add_zero]
  · rw [spike_self h]
    ring

private theorem approx_eval (f : C) (L : Lp) (F : Finset X) :
    ev L (approx f F) = f.val tip * ev L (const 1) +
      ∑ x ∈ F, (f.val x - f.val tip) * ev L (spike x) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h : approx f ∅ = (⟨fun x => f.val tip * (const 1 : C).val x,
        continuous_const.mul (const 1).property⟩ : C) := by
      apply Subtype.ext
      funext x
      simp only [approx, Finset.sum_empty, add_zero, const, mul_one]
    rw [h, Finset.sum_empty, add_zero]
    exact L.property.2 _ _
  | @insert x F hx ih =>
    have h : approx f (insert x F) = step (approx f F) (f.val x - f.val tip) (spike x) := by
      apply Subtype.ext
      funext y
      simp only [approx, step, Finset.sum_insert hx]
      ring
    rw [h, ev_step, ih, Finset.sum_insert hx]
    ring

private def formula (F : Finset X) (w : Option X → ℝ) (f : C) : ℝ :=
  f.val tip * w none + ∑ x ∈ F, (f.val x - f.val tip) * w (some x)

private def combo (F : Finset X) (w : Option X → ℝ) : Lp := by
  refine ⟨⟨formula F w, ?_⟩, ?_, ?_⟩
  · exact ((continuous_at_point tip).mul continuous_const).add
      (continuous_finsetSum F fun x _ =>
        ((continuous_at_point x).sub (continuous_at_point tip)).mul continuous_const)
  · intro f g
    simp only [formula]
    rw [add_mul, add_add_add_comm (f.val tip * w none) (g.val tip * w none)
      (∑ x ∈ F, (f.val x - f.val tip) * w (some x))
      (∑ x ∈ F, (g.val x - g.val tip) * w (some x)) |>.symm]
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  · intro r f
    simp only [formula, mul_add, Finset.mul_sum, mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem combo_continuous (F : Finset X) : Continuous (combo F) := by
  apply continuous_into_dual
  intro f
  exact (continuous_const.mul (continuous_apply none)).add
    (continuous_finsetSum F fun x _ => continuous_const.mul (continuous_apply (some x)))

private def coeff (L : Lp) : Option X → ℝ
  | none => ev L (const 1)
  | some x => ev L (spike x)

private theorem representation (L : Lp) (F : Finset X)
    (h : ∀ x ∉ F, ev L (spike x) = 0) : combo F (coeff L) = L := by
  classical
  apply dual_ext
  intro f
  have ht : Tendsto (fun G => ev L (approx f G)) atTop (𝓝 (ev L f)) :=
    (L.val.property.tendsto _).comp (approx_tendsto f)
  refine tendsto_nhds_unique (tendsto_nhds_of_eventually_eq ?_) ht
  filter_upwards [eventually_ge_atTop F] with G hG
  rw [approx_eval]
  change _ = f.val tip * ev L (const 1) + ∑ x ∈ F, (f.val x - f.val tip) * ev L (spike x)
  exact congrArg (_ + ·) (Finset.sum_subset hG (fun x _ hx => by rw [h x hx, mul_zero])).symm

private def first (n : ℕ) : Finset X := by
  classical
  exact (Finset.range n).biUnion fun k => Finset.univ.image (cell k)

private theorem first_mono {m n : ℕ} (h : m ≤ n) : first m ⊆ first n := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)

private theorem support {H : Set Lp} (hH : IsCompact H) :
    ∃ n, ∀ L ∈ H, ∀ x ∉ first n, ev L (spike x) = 0 := by
  classical
  obtain ⟨n, hn⟩ := eventually_atTop.1 (block_vanishes hH)
  refine ⟨n, fun L hL x hx => ?_⟩
  cases x with
  | extra b => exact b.elim
  | tip =>
    rw [spike_tip]
    have h : (const (X := X) 0) = (⟨fun x => 0 * (const 1 : C).val x,
        continuous_const.mul (const 1).property⟩ : C) := by
      apply Subtype.ext
      funext
      simp only [const, mul_one]
    exact (congrArg (ev L) h).trans ((L.property.2 0 _).trans (zero_mul _))
  | cell k q =>
    apply hn k _ q L hL
    by_contra! hk
    apply hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩

private def box (n : ℕ) : Set (Option X → ℝ) :=
  Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ))

/-- A countable family of compact subsets cofinal among all compact subsets. -/
theorem first_hemicompact : IsHemicompact (LpSpace (Pt Empty)) := by
  classical
  refine ⟨fun n => combo (first n) '' box n, fun n =>
    isCompact_Icc.image (combo_continuous _), ?_⟩
  intro H hH
  obtain ⟨m, hm⟩ := support hH
  have hsub : ∀ᶠ n : ℕ in atTop, ∀ x ∈ first m, ∀ L ∈ H, |ev L (spike x)| ≤ (n : ℝ) :=
    (first m).eventually_all.mpr fun x _ => eventually_bounded hH (spike x)
  obtain ⟨n, hn, hc, hx⟩ :=
    ((eventually_ge_atTop m).and ((eventually_bounded hH (const 1)).and hsub)).exists
  refine ⟨n, fun L hL => ⟨coeff L, ?_, representation L _
    (fun x h => hm L hL x fun hx => h (first_mono hn hx))⟩⟩
  have hb (y : Option X) : |coeff L y| ≤ (n : ℝ) := by
    cases y with
    | none => exact hc L hL
    | some x =>
      by_cases h : x ∈ first m
      · exact hx x h L hL
      · simp only [coeff, hm L hL x h, abs_zero, Nat.cast_nonneg]
  exact ⟨fun y => (abs_le.mp (hb y)).1, fun y => (abs_le.mp (hb y)).2⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0644

end
end
end _Consolidated_025

-- Source: TbeOp3216/KappaPseudocompact.lean
section _Consolidated_026

/-!
# `κ`-pseudocompactness through the Stone–Čech compactification

For an infinite cardinal `κ`, a space `P` is `κ`-pseudocompact (every continuous image in a
Tychonoff space of weight at most `κ` is compact) if and only if every nonempty intersection of
at most `κ` open subsets of `StoneCech P` meets the image of `P`. This is a theorem of T. Retta
(Czechoslovak Math. J. 43(118) (1993), Theorem 1; cited as Theorem 1.3 by M. Krupski,
arXiv:2211.13266, which was read; Retta's paper was not read), extending Hewitt's
characterization of pseudocompact spaces through `G_δ`-subsets of the Stone–Čech
compactification. We prove:

* `pseudocompactSpace_of_isKappaPseudocompact`: a `κ`-pseudocompact space is pseudocompact;
* `gKappaMeets_of_isKappaPseudocompact`: the forward direction of Retta's theorem;
* `isKappaPseudocompact_of_gKappaMeets`: the backward direction.

No separation axiom on `P` is needed for these statements. The proofs are standard-style
arguments written by the agents (separating a point of a `G_κ`-set by Urysohn functions into a
cube of weight at most `κ`; embedding a Tychonoff space of weight at most `κ` into a cube), not
claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology TopologyByExample.OpenProblems TopologyByExample.OpenProblems.TkachukCpVol4
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

variable {P : Type} [TopologicalSpace P]

/-- A `κ`-pseudocompact space, for infinite `κ`, is pseudocompact. -/
theorem pseudocompactSpace_of_isKappaPseudocompact {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (h : IsKappaPseudocompact P κ) : PseudocompactSpace P := by
  refine ⟨fun f => ?_⟩
  have hc := h ℝ f inferInstance (topWeight_real_le.trans hκ) f.continuous
  exact ⟨hc.bddAbove, hc.bddBelow⟩

/-- Forward direction of Retta's theorem: for infinite `κ`, if `P` is `κ`-pseudocompact then
every nonempty `G_κ`-subset of `StoneCech P` meets the image of `P`. -/
theorem gKappaMeets_of_isKappaPseudocompact {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (h : IsKappaPseudocompact P κ) : GKappaMeets κ P := by
  rintro G ⟨𝒰, h𝒰o, h𝒰κ, rfl⟩ ⟨p, hp⟩
  have hu : ∀ U : 𝒰, ∃ u : StoneCech P → ℝ, Continuous u ∧ u p = 0 ∧ EqOn u 1 (U.val)ᶜ ∧
      ∀ q, u q ∈ Icc (0 : ℝ) 1 := fun U => by
    obtain ⟨u, hu, h0, h1, h01⟩ := exists_urysohn isClosed_singleton
      (h𝒰o U.val U.property).isClosed_compl
      (disjoint_singleton_left.2 (fun h' => h' (hp U.val U.property)))
    exact ⟨u, hu, h0 rfl, h1, h01⟩
  choose u hu hu0 hu1 hu01 using hu
  let F : StoneCech P → (𝒰 → unitInterval) := fun q U => ⟨u U q, hu01 U q⟩
  have hF : Continuous F := continuous_pi fun U => (hu U).subtype_mk _
  have hc : IsCompact (range (F ∘ stoneCechUnit)) :=
    h _ _ inferInstance (topWeight_pi_unitInterval_le hκ h𝒰κ)
      (hF.comp continuous_stoneCechUnit)
  have hsub : closure (range (stoneCechUnit : P → StoneCech P)) ⊆
      F ⁻¹' range (F ∘ stoneCechUnit) :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩) (hc.isClosed.preimage hF)
  rw [denseRange_stoneCechUnit.closure_range] at hsub
  obtain ⟨x, hx⟩ := hsub (mem_univ p)
  refine ⟨x, fun U hU => ?_⟩
  by_contra hxU
  have h1 : u ⟨U, hU⟩ (stoneCechUnit x) = 1 := hu1 ⟨U, hU⟩ hxU
  have h2 : u ⟨U, hU⟩ (stoneCechUnit x) = u ⟨U, hU⟩ p :=
    congrArg Subtype.val (congrFun hx ⟨U, hU⟩)
  rw [h1, hu0] at h2
  exact one_ne_zero h2

/-- Backward direction of Retta's theorem: for infinite `κ`, if every nonempty `G_κ`-subset of
`StoneCech P` meets the image of `P`, then `P` is `κ`-pseudocompact. -/
theorem isKappaPseudocompact_of_gKappaMeets {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (h : GKappaMeets κ P) : IsKappaPseudocompact P κ := by
  intro Z _ g _ hZ hg
  obtain ⟨I, e, hI, he⟩ := exists_isEmbedding_pi_unitInterval hκ hZ
  have heg : Continuous (e ∘ g) := he.continuous.comp hg
  set F := stoneCechExtend heg
  have hF : Continuous F := continuous_stoneCechExtend heg
  have hFι : ∀ x, F (stoneCechUnit x) = e (g x) := fun x => stoneCechExtend_stoneCechUnit heg x
  have hrange : range F = e '' range g := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      let V : I × ℕ → Set (StoneCech P) := fun j =>
        {q | dist (F q j.1) (F p j.1) < 1 / ((j.2 : ℝ) + 1)}
      have hG : IsGKappa κ (⋂₀ range V) := by
        refine ⟨range V, ?_, ?_, rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact isOpen_lt ((continuous_apply j.1).comp hF |>.dist continuous_const)
            continuous_const
        · refine Cardinal.mk_range_le.trans ?_
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
          exact (mul_le_mul' hI hκ).trans (Cardinal.mul_eq_self hκ).le
      have hpG : p ∈ ⋂₀ range V := by
        rintro _ ⟨j, rfl⟩
        change dist (F p j.1) (F p j.1) < 1 / ((j.2 : ℝ) + 1)
        rw [dist_self]
        positivity
      obtain ⟨x, hx⟩ := h _ hG ⟨p, hpG⟩
      refine ⟨g x, ⟨x, rfl⟩, ?_⟩
      rw [← hFι]
      funext i
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hx (V (i, n)) ⟨(i, n), rfl⟩ : _).le.trans hn.le
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨stoneCechUnit x, hFι x⟩
  rw [he.isInducing.isCompact_iff, ← hrange]
  exact isCompact_range hF

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_026

-- Source: TbeOp3216/Supports.lean
section _Consolidated_027

/-!
# Supports of points under a pointwise uniformly continuous map of function spaces

Let `P` and `Q` be pseudocompact and `Φ : C_p(P) → C_p(Q)`. For a point `q` of `StoneCech Q`
we study the families `A_n(q)` (`InA`) and `A(q)` (`InAny`) and the support `supp Φ q`. We show:

* `A_n(q)` grows with `n` and is closed upwards among closed sets;
* `A(q)` is closed under finite intersections (`InA.inter`);
* if `Φ` is a bijection, the empty set is not in `A(q)` (`not_inA_empty`);
* if `Φ` is pointwise uniformly continuous, for `y ∈ Q` the family `A(y)` contains the image of
  a finite subset of `P` (`exists_inA_image_finset`);
* the points `q` for which `A_n(q)` contains a set of at most `m` points form a closed set
  (`isClosed_setOf_inA_range`), so by a Hewitt-type argument every `A(q)` contains a finite set
  (`exists_finite_inAny`);
* consequently `supp Φ q` belongs to `A(q)`, is finite and nonempty, and lies in the image of `P`
  when `q` does (`inAny_supp`, `supp_finite`, `supp_nonempty`, `supp_unit_subset`).

The statements and most arguments follow M. Krupski, *On κ-pseudocompactess and uniform
homeomorphisms of function spaces*, arXiv:2211.13266, Proposition 2.1, Lemmas 2.3 and 2.5 and
Corollary 2.4. Two simplifications are the agents' own: in place of the Vietoris hyperspace we use
`m`-tuples of points, and the support is first shown to belong to `A(q)` (by intersecting a
finite member of `A(q)` with finitely many other members, as in the paper), so that its
nonemptiness follows from `∅ ∉ A(q)` without the paper's compactness argument.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologyByExample.OpenProblems TopologyByExample.OpenProblems.TkachukCpVol4

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [PseudocompactSpace P] [PseudocompactSpace Q]

/-- `A_n(q)` grows with `n`. -/
theorem InA.mono_nat {Φ : CpSpace P → CpSpace Q} {n m : ℕ} {q : StoneCech Q}
    {K : Set (StoneCech P)} (h : InA Φ n q K) (hnm : n ≤ m) : InA Φ m q K :=
  ⟨h.1, fun f g hfg => (h.2 f g hfg).trans (by exact_mod_cast hnm)⟩

/-- A closed set containing a member of `A_n(q)` is in `A_n(q)`. -/
theorem InA.mono_set {Φ : CpSpace P → CpSpace Q} {n : ℕ} {q : StoneCech Q}
    {K L : Set (StoneCech P)} (h : InA Φ n q K) (hKL : K ⊆ L) (hL : IsClosed L) :
    InA Φ n q L :=
  ⟨hL, fun f g hfg => h.2 f g fun x hx => hfg x (hKL hx)⟩

/-- For a bijection `Φ`, the empty set is in no `A_n(q)`. -/
theorem not_inA_empty (Φ : CpSpace P ≃ CpSpace Q) (n : ℕ) (q : StoneCech Q) :
    ¬ InA Φ n q ∅ := by
  rintro ⟨-, h⟩
  have := h (Φ.symm (constCp ((n : ℝ) + 1))) (Φ.symm (constCp 0)) (by simp)
  simp only [Equiv.apply_symm_apply, ext_constCp, sub_zero] at this
  rw [abs_of_pos (by positivity)] at this
  linarith

/-- Krupski's Lemma 2.5, first part: `A(q)` is closed under intersections. -/
theorem InA.inter {Φ : CpSpace P → CpSpace Q} {n₁ n₂ : ℕ} {q : StoneCech Q}
    {K₁ K₂ : Set (StoneCech P)} (h₁ : InA Φ n₁ q K₁) (h₂ : InA Φ n₂ q K₂) :
    InA Φ (n₁ + n₂) q (K₁ ∩ K₂) := by
  refine ⟨h₁.1.inter h₂.1, fun f g hfg => ?_⟩
  set U : Set (StoneCech P) := {x | |ext f x - ext g x| < 1} with hU
  have hUo : IsOpen U :=
    isOpen_lt (continuous_abs.comp ((continuous_ext f).sub (continuous_ext g))) continuous_const
  obtain ⟨u, hu, hu0, hu1, hu01⟩ := exists_urysohn (h₂.1.sdiff hUo) h₁.1
    (by
      rw [Set.disjoint_left]
      rintro x ⟨hx2, hxU⟩ hx1
      exact hxU (hfg x ⟨hx1, hx2⟩))
  have hH : Continuous fun x => u x * (ext f x - ext g x) + ext g x :=
    (hu.mul ((continuous_ext f).sub (continuous_ext g))).add (continuous_ext g)
  set h := ofBeta hH
  have e1 := h₁.2 f h (fun x hx => by
    rw [ext_ofBeta, hu1 hx, Pi.one_apply]; simp)
  have e2 := h₂.2 h g (fun x hx => by
    rw [ext_ofBeta]
    simp only [add_sub_cancel_right, abs_mul]
    by_cases hxU : x ∈ U
    · rw [abs_of_nonneg (hu01 x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hu01 x).2) hxU
    · rw [hu0 ⟨hx, hxU⟩, Pi.zero_apply]; simp only [abs_zero, zero_mul, zero_lt_one])
  calc |ext (Φ f) q - ext (Φ g) q|
      ≤ |ext (Φ f) q - ext (Φ h) q| + |ext (Φ h) q - ext (Φ g) q| := abs_sub_le _ _ _
    _ ≤ n₁ + n₂ := add_le_add e1 e2
    _ = ((n₁ + n₂ : ℕ) : ℝ) := by push_cast; ring

/-- `A(q)` is closed under binary intersections. -/
theorem InAny.inter {Φ : CpSpace P → CpSpace Q} {q : StoneCech Q} {K₁ K₂ : Set (StoneCech P)}
    (h₁ : InAny Φ q K₁) (h₂ : InAny Φ q K₂) : InAny Φ q (K₁ ∩ K₂) :=
  let ⟨_, h₁⟩ := h₁
  let ⟨_, h₂⟩ := h₂
  ⟨_, h₁.inter h₂⟩

/-- `A(q)` is closed under finite intersections. -/
theorem InAny.inter_biInter_finset {ι : Type*} {Φ : CpSpace P → CpSpace Q} {q : StoneCech Q}
    {L : Set (StoneCech P)} (hL : InAny Φ q L) {K : ι → Set (StoneCech P)} (s : Finset ι)
    (hK : ∀ i ∈ s, InAny Φ q (K i)) : InAny Φ q (L ∩ ⋂ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iInter_of_empty, iInter_univ, subset_univ,
      inf_of_le_left] using hL
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert, ← inter_assoc, inter_right_comm]
    exact (ih fun i hi => hK i (Finset.mem_insert_of_mem hi)).inter
      (hK a (Finset.mem_insert_self a s))

/-- `A(q)` is closed under finite intersections, indexed by a finite set. -/
theorem InAny.inter_biInter {ι : Type*} {Φ : CpSpace P → CpSpace Q} {q : StoneCech Q}
    {L : Set (StoneCech P)} (hL : InAny Φ q L) {K : ι → Set (StoneCech P)} {s : Set ι}
    (hs : s.Finite) (hK : ∀ i ∈ s, InAny Φ q (K i)) : InAny Φ q (L ∩ ⋂ i ∈ s, K i) := by
  have := hL.inter_biInter_finset hs.toFinset (K := K) (fun i hi => hK i (by simpa using hi))
  simpa only [Finite.mem_toFinset] using this

/-- Krupski's Proposition 2.1: for a pointwise uniformly continuous `Φ` and `y ∈ Q`, some
`A_n(y)` contains the image of a finite subset of `P`. -/
theorem exists_inA_image_finset {Φ : CpSpace P → CpSpace Q}
    (hΦ : IsPointwiseUniformContinuous Φ) (y : Q) :
    ∃ (n : ℕ) (F : Finset P), InA Φ n (stoneCechUnit y) (stoneCechUnit '' (F : Set P)) := by
  obtain ⟨F, δ, hδ, hF⟩ := hΦ {y} 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  refine ⟨n, F, (F.finite_toSet.image _).isClosed, fun f g hfg => ?_⟩
  simp only [ext_unit]
  -- the segment from `f` to `g`
  let c : ℝ → CpSpace P := fun t =>
    ⟨fun x => f.val x + t * (g.val x - f.val x),
      f.property.add (continuous_const.mul (g.property.sub f.property))⟩
  have hc0 : c 0 = f := Subtype.ext (funext fun x => by simp only [zero_mul, add_zero, c])
  have hc1 : c 1 = g := Subtype.ext (funext fun x => by simp only [one_mul, add_sub_cancel, c])
  have step : ∀ k : ℕ, |(Φ (c (k / n))).val y - (Φ (c ((k + 1 : ℕ) / n))).val y| < 1 := by
    intro k
    refine hF _ _ (fun x hx => ?_) y (Finset.mem_singleton_self y)
    have hx' := hfg (stoneCechUnit x) (mem_image_of_mem _ hx)
    simp only [ext_unit] at hx'
    have : (c (k / n)).val x - (c ((k + 1 : ℕ) / n)).val x = 1 / n * (f.val x - g.val x) := by
      simp only [c]; push_cast; field_simp; ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (n : ℝ) * |f.val x - g.val x| ≤ 1 / n * 1 :=
          mul_le_mul_of_nonneg_left hx'.le (by positivity)
      _ < δ := by simpa only [one_div, mul_one] using hnδ
  have tele : ∀ k : ℕ, |(Φ (c 0)).val y - (Φ (c (k / n))).val y| ≤ k := by
    intro k
    induction k with
    | zero => simp only [CharP.cast_eq_zero, zero_div, sub_self, abs_zero, Std.le_refl]
    | succ k ih =>
      calc |(Φ (c 0)).val y - (Φ (c ((k + 1 : ℕ) / n))).val y|
          ≤ |(Φ (c 0)).val y - (Φ (c (k / n))).val y|
            + |(Φ (c (k / n))).val y - (Φ (c ((k + 1 : ℕ) / n))).val y| := abs_sub_le _ _ _
        _ ≤ k + 1 := add_le_add ih (step k).le
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have := tele n
  rwa [div_self hn0.ne', hc0, hc1] at this

/-- Krupski's Lemma 2.3, with `m`-tuples in place of the Vietoris hyperspace: the points `q` for
which `A_n(q)` contains a set of at most `m` points form a closed set. -/
theorem isClosed_setOf_inA_range (Φ : CpSpace P → CpSpace Q) (n m : ℕ) :
    IsClosed {q : StoneCech Q | ∃ x : Fin m → StoneCech P, InA Φ n q (range x)} := by
  set Z : Set (StoneCech Q × (Fin m → StoneCech P)) := {z | InA Φ n z.1 (range z.2)} with hZ
  have hZc : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨q, x⟩ hqx
    simp only [hZ, mem_compl_iff, mem_ofPred_eq, InA, (finite_range x).isClosed, true_and,
      not_forall, not_le] at hqx
    obtain ⟨f, g, hfg, hlt⟩ := hqx
    have cf := continuous_ext f
    have cg := continuous_ext g
    refine ⟨{q' | (n : ℝ) < |ext (Φ f) q' - ext (Φ g) q'|} ×ˢ
      {x' | ∀ i, |ext f (x' i) - ext g (x' i)| < 1}, ?_, ?_, ?_⟩
    · rintro ⟨q', x'⟩ ⟨h1, h2⟩ hZ'
      have := hZ'.2 f g (by rintro _ ⟨i, rfl⟩; exact h2 i)
      exact absurd this (not_le.2 h1)
    · refine IsOpen.prod (isOpen_lt continuous_const
        (continuous_abs.comp ((continuous_ext _).sub (continuous_ext _)))) ?_
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_abs.comp
        ((cf.comp (continuous_apply i)).sub (cg.comp (continuous_apply i)))) continuous_const
    · exact ⟨hlt, fun i => hfg _ ⟨i, rfl⟩⟩
  have : {q : StoneCech Q | ∃ x : Fin m → StoneCech P, InA Φ n q (range x)} = Prod.fst '' Z := by
    ext q; simp only [mem_ofPred_eq, hZ, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hZc

/-- Krupski's Corollary 2.4: every `A(q)` contains a finite set. -/
theorem exists_finite_inAny (Φ : CpSpace P ≃ CpSpace Q) (hΦ : IsPointwiseUniformContinuous ⇑Φ)
    (q : StoneCech Q) : ∃ F : Set (StoneCech P), F.Finite ∧ InAny Φ q F := by
  let C : ℕ → Set (StoneCech Q) := fun k =>
    {q | ∃ x : Fin (Nat.unpair k).2 → StoneCech P, InA Φ (Nat.unpair k).1 q (range x)}
  have hcov := iUnion_eq_univ_of_closed C (fun k => isClosed_setOf_inA_range _ _ _) (fun y => by
    obtain ⟨n, F, hF⟩ := exists_inA_image_finset hΦ y
    have hx : ∃ x : Fin F.card → StoneCech P, InA Φ n (stoneCechUnit y) (range x) := by
      refine ⟨fun i => stoneCechUnit (F.equivFin.symm i).val, ?_⟩
      convert hF using 1
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (F.equivFin.symm i).property, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨F.equivFin ⟨a, ha⟩, by simp only [Equiv.symm_apply_apply]⟩
    refine ⟨Nat.pair n F.card, ?_⟩
    change ∃ x : Fin (Nat.unpair (Nat.pair n F.card)).2 → StoneCech P,
      InA Φ (Nat.unpair (Nat.pair n F.card)).1 (stoneCechUnit y) (range x)
    rwa [Nat.unpair_pair])
  have hq : q ∈ ⋃ k, C k := hcov ▸ mem_univ q
  obtain ⟨k, x, hx⟩ := mem_iUnion.1 hq
  exact ⟨range x, finite_range x, _, hx⟩

/-- The support of `q` lies in every member of `A(q)`. -/
theorem supp_subset_of_inAny {Φ : CpSpace P → CpSpace Q} {q : StoneCech Q}
    {K : Set (StoneCech P)} (h : InAny Φ q K) : supp Φ q ⊆ K :=
  sInter_subset_of_mem h

/-- Krupski's Lemma 2.5: the support of `q` belongs to `A(q)`. -/
theorem inAny_supp (Φ : CpSpace P ≃ CpSpace Q) (hΦ : IsPointwiseUniformContinuous ⇑Φ)
    (q : StoneCech Q) : InAny Φ q (supp Φ q) := by
  obtain ⟨F, hF, hFA⟩ := exists_finite_inAny Φ hΦ q
  have h : ∀ x ∈ F \ supp Φ q, ∃ K, InAny Φ q K ∧ x ∉ K := fun x hx => by
    have := hx.2
    simp only [supp, mem_sInter, mem_ofPred_eq, not_forall] at this
    obtain ⟨K, hK, hxK⟩ := this
    exact ⟨K, hK, hxK⟩
  choose! K hK hxK using h
  have heq : supp Φ q = F ∩ ⋂ x ∈ F \ supp Φ q, K x := by
    apply Subset.antisymm
    · exact subset_inter (supp_subset_of_inAny hFA)
        (subset_iInter₂ fun x hx => supp_subset_of_inAny (hK x hx))
    · intro z ⟨hzF, hz⟩
      by_contra hzs
      exact hxK z ⟨hzF, hzs⟩ (mem_iInter₂.1 hz z ⟨hzF, hzs⟩)
  rw [heq]
  exact hFA.inter_biInter hF.sdiff (fun x hx => hK x hx)

/-- The support of `q` is finite. -/
theorem supp_finite (Φ : CpSpace P ≃ CpSpace Q) (hΦ : IsPointwiseUniformContinuous ⇑Φ)
    (q : StoneCech Q) : (supp Φ q).Finite :=
  let ⟨_, hF, hFA⟩ := exists_finite_inAny Φ hΦ q
  hF.subset (supp_subset_of_inAny hFA)

/-- The support of `q` is nonempty. -/
theorem supp_nonempty (Φ : CpSpace P ≃ CpSpace Q) (hΦ : IsPointwiseUniformContinuous ⇑Φ)
    (q : StoneCech Q) : (supp Φ q).Nonempty := by
  rw [← ne_empty_iff_nonempty]
  intro h
  obtain ⟨n, hn⟩ := inAny_supp Φ hΦ q
  rw [h] at hn
  exact not_inA_empty Φ n q hn

/-- The support of a point of `Q` lies in the image of `P`. -/
theorem supp_unit_subset (Φ : CpSpace P ≃ CpSpace Q) (hΦ : IsPointwiseUniformContinuous ⇑Φ)
    (y : Q) : supp Φ (stoneCechUnit y) ⊆ range stoneCechUnit := by
  obtain ⟨n, F, hF⟩ := exists_inA_image_finset hΦ y
  exact (supp_subset_of_inAny ⟨n, hF⟩).trans (image_subset_range _ _)

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_027

-- Source: TbeOp0449/Rigid/Stages.lean
section _Consolidated_028

/-!
# Choosing graph points by transfinite recursion

A stage fixes two heights at a fresh label. For every other fresh label
reached by its tests it fixes a common height avoiding all those outputs.
Every later stage avoids old labels and all labels reachable from the old
points using the later stage's own tests.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Cardinal Topology Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

/-- The choices made at one stage of the construction. -/
structure Choice where
  /-- A new label witnessing the tests at this stage. -/
  label : R
  /-- Heights of the two points over this label. -/
  heights : Z
  /-- A common height for any other newly reached label. -/
  other : R

/-- The indicated point on the selected pair. -/
def Choice.p (v : Choice) (b : Bool) := point v.label v.heights b

/-- Heights to be assigned if a label is covered first at this stage. -/
def Choice.height (v : Choice) (b : Bool) (t : R) : R := by
  classical
  exact if t = v.label then (v.p b).2 else v.other

/-- The labels reached at this stage, including its main label. -/
def covers (Q : ℕ → Code) (v : Choice) : Set R :=
  insert v.label (range fun i : ℕ × Bool ↦ (eval (Q i.1) (v.p i.2)).1)

/-- The labels to avoid because of one previous stage and the current tests. -/
def forbidden (P : ℕ → Code) (v : Choice) (Q : ℕ → Code) : Set R :=
  covers P v ∪ ⋃ i : ℕ × Bool, (fun t ↦ (eval (Q i.1) (t, v.height i.2 t)).1) '' covers P v

/-- Each old stage excludes at most countably many labels. -/
theorem forbidden_countable (P : ℕ → Code) (v : Choice) (Q : ℕ → Code) :
    (forbidden P v Q).Countable := by
  have hc : (covers P v).Countable := (countable_range _).insert _
  exact hc.union (countable_iUnion fun _ ↦ hc.image _)

/-- The tests neither swap heights nor output the reserve height. -/
def Good (Q : ℕ → Code) (v : Choice) : Prop :=
  (∀ n b, ¬ Reads (Q n) (v.p b) (v.p (!b))) ∧
  ∀ n b, (eval (Q n) (v.p b)).2 ≠ v.other

private theorem fresh {s : Set R} (h : #s < 𝔠) : ∃ r, r ∉ s := by
  by_contra! hn
  rw [eq_univ_of_forall hn, mk_univ, mk_unitInterval] at h
  exact lt_irrefl _ h

private theorem new_choice (Q : Stage → ℕ → Code) (i : Stage) (v : Iio i → Choice) :
    ∃ w, Good (Q i) w ∧ ∀ j : Iio i, w.label ∉ forbidden (Q j) (v j) (Q i) := by
  let F (j : Iio i) := forbidden (Q j) (v j) (Q i)
  have hsmall : #(⋃ j, F j) < 𝔠 := by
    have h : (⨆ j, #(F j)) ≤ ℵ₀ :=
      ciSup_le' fun _ ↦ le_aleph0_iff_set_countable.mpr (forbidden_countable _ _ _)
    exact (mk_iUnion_le F).trans_lt (mul_lt_of_lt aleph0_lt_continuum.le (prev_small i)
      (h.trans_lt aleph0_lt_continuum))
  obtain ⟨r, hr⟩ := fresh hsmall
  obtain ⟨z, hz⟩ := choose_heights r (Q i)
  let t := fun j : ℕ × Bool ↦ (eval (Q i j.1) (point r z j.2)).2
  obtain ⟨u, hu⟩ := fresh ((le_aleph0_iff_set_countable.mpr (countable_range t)).trans_lt
    aleph0_lt_continuum)
  exact ⟨⟨r, z, u⟩, ⟨hz, fun n b he ↦ hu ⟨(n, b), he⟩⟩,
    fun j h ↦ hr (mem_iUnion.mpr ⟨j, h⟩)⟩

/-- Make a choice at every stage, respecting all earlier choices. -/
theorem choose_all (Q : Stage → ℕ → Code) :
    ∃ v : Stage → Choice, (∀ i, Good (Q i) (v i)) ∧
      ∀ j i, j < i → (v i).label ∉ forbidden (Q j) (v j) (Q i) := by
  let next (i : Stage) (v : ∀ j : Stage, j < i → Choice) :=
    (new_choice Q i (fun j ↦ v j.val j.property)).choose
  let v : Stage → Choice := wellFounded_lt.fix next
  have he (i) : v i = next i (fun j _ ↦ v j) := wellFounded_lt.fix_eq next i
  refine ⟨v, fun i ↦ ?_, fun j i h ↦ ?_⟩
  · rw [he i]
    exact (new_choice Q i (fun j ↦ v j)).choose_spec.1
  rw [he i]
  exact (new_choice Q i (fun j ↦ v j)).choose_spec.2 ⟨j, h⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

end
end _Consolidated_028

-- Source: TbeOp0449/Rep.lean
section _Consolidated_029

/-!
# Matrices of the two transforms

We record the exact representation of each coordinate by a finite sum.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449

namespace Sky

variable {d : Bool → R → R} {δ : Bool → ℕ}

variable {η : Bool → ℕ}

/-- A finite-row presentation of a map on pointwise function spaces. -/
structure Rep (d : Bool → R → R) (δ η : Bool → ℕ) where
  /-- The underlying function. -/
  T : CpSpace (Sky d δ) → CpSpace (Sky d η)
  /-- The coefficient rows. -/
  a : Sky d η → Sky d δ →₀ ℝ
  /-- The evaluation formula. -/
  ha : ∀ (f : CpSpace (Sky d δ)) y,
    (T f).val y = ∑ x ∈ (a y).support, a y x * f.val x

/-- All physical indices, including an unpaired leading segment. -/
def line (δ : Bool → ℕ) (b : Bool) (r : R) (m : ℕ) : Sky d δ := node b m r

theorem injective_line (b : Bool) (r : R) : Injective (line (d := d) δ b r) := by
  intro i j h
  exact (node.inj h).2.1

/-- A row has no support on the opposite branch at the specified label. -/
def Separate (T : Rep d δ η) (r : R) : Prop :=
  ∀ b n m, node (!b) m r ∉ (T.a (node b n r)).support

/-- A two-step path returning to a given branch and label stayed there throughout. -/
def Feedback (T : Rep d δ η) (S : Rep d η δ) (r : R) : Prop :=
  ∀ b n x, x ∈ (T.a (node b n r)).support →
    ∀ m, node b m r ∈ (S.a x).support → x ∈ range (line δ b r)

end Sky

end TopologyByExample.OpenProblems.Solutions.TbeOp0449

end
end _Consolidated_029

-- Source: TbeOp0644.lean
section _Consolidated_030

/-!
# Homeomorphic pointwise function spaces with nonhomeomorphic weak duals

This gives a negative answer to Tkachuk, Vol. 4, Open Problem 4.2.22 (Arhangel'skii
and Choban, 1989). The two spaces differ by an extra sequence converging to the
distinguished point. Permuting the block aggregates gives the homeomorphism of
function spaces. Hemicompactness distinguishes the duals. In the dual of the second space,
shrinking finite sums of evaluations along the extra sequence escape any proposed
countable compact exhaustion.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

public section
noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0644

open Filter Set Topology OpenProblems OpenProblems.TkachukCpVol4

open Pt

private abbrev Y := Pt ℕ
private abbrev CY := CpSpace Y
private abbrev DualY := LpSpace Y

private def scale (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
private def weight (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private theorem weight_bound (m : ℕ) : ∑ i ∈ Finset.range m, weight i ≤ 2 := by
  unfold weight
  linarith [geom_sum_mul_neg (1 / 2 : ℝ) m, show 0 < (1 / 2 : ℝ) ^ m from weight_pos m]

private def partialSum (k m : ℕ) : DualY := by
  let F (f : CY) := scale k * ∑ i ∈ Finset.range m, weight i * f.val (extra i)
  refine ⟨⟨F, ?_⟩, ?_, ?_⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_at_point (extra i)))
  · intro f g
    simp only [F, mul_add, Finset.sum_add_distrib]
  · intro r f
    simp only [F]
    rw [mul_left_comm r, Finset.mul_sum _ _ r]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem partial_spike {i m : ℕ} (k : ℕ) (hi : i < m) :
    ev (partialSum k m) (spike (extra i)) = scale k * weight i := by
  change scale k * (∑ j ∈ Finset.range m, weight j * (spike (extra i)).val (extra j)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [spike_self (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]), mul_one]
  · intro j _ hji
    rw [spike_other (by simpa only [ne_eq, extra.injEq] using hji.symm), mul_zero]

/-- The values on infinitely many point indicators cannot all have the prescribed
nonzero coefficients. Rescaled indicators still tend to zero pointwise. -/
private theorem missing (k : ℕ) (L : DualY) :
    ¬ ∀ i : ℕ, ev L (spike (extra i)) = scale k * weight i := by
  intro h
  let r (i : ℕ) := (scale k * weight i)⁻¹
  let g (i : ℕ) : CY := step (const 0) (r i) (spike (extra i))
  have hg : Tendsto g atTop (𝓝 (const 0)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_nhds_of_eventually_eq
    have hx : ∀ᶠ i in atTop, extra i ≠ x := by
      cases x with
      | extra b =>
        filter_upwards [eventually_gt_atTop b] with i hi
        simpa only [ne_eq, extra.injEq] using hi.ne'
      | _ => exact Eventually.of_forall fun _ => by simp
    filter_upwards [hx] with i hi
    change (0 : ℝ) + r i * (spike (extra i)).val x = 0
    rw [spike_other hi, mul_zero, add_zero]
  have ht : Tendsto (fun i => ev L (g i)) atTop (𝓝 (ev L (const 0))) :=
    (L.val.property.tendsto _).comp hg
  have he (i : ℕ) : ev L (g i) = ev L (const 0) + 1 := by
    unfold g r
    rw [ev_step, h i, inv_mul_cancel₀ (mul_pos (scale_pos k) (weight_pos i)).ne']
  have hfalse := tendsto_nhds_unique ht
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall he))
  linarith

private theorem escape {H : Set DualY} (hH : IsCompact H) (k : ℕ) :
    ∃ m, partialSum k m ∉ H := by
  by_contra! hn
  let S (i : ℕ) := {L : DualY | ev L (spike (extra i)) = scale k * weight i}
  have hc (i) : IsClosed (S i) := isClosed_eq (continuous_ev _) continuous_const
  have hf (F : Finset ℕ) : (H ∩ ⋂ i ∈ F, S i).Nonempty := by
    refine ⟨partialSum k (F.sup id + 1), hn _, mem_iInter₂.mpr fun i hi => ?_⟩
    exact partial_spike k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  obtain ⟨L, _, hL⟩ := hH.inter_iInter_nonempty S hc hf
  exact missing k L (mem_iInter.mp hL)

private theorem tends_to_zero (m : ℕ → ℕ) :
    Tendsto (fun k => partialSum k (m k)) atTop (𝓝 (partialSum 0 0)) := by
  apply tendsto_into_dual
  intro f
  have ht := (extra_tendsto f.property).abs
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hb (i : ℕ) : |f.val (extra i)| ≤ M := hM (mem_range_self i)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hzero : ev (partialSum 0 0) f = 0 := by
    change scale 0 * (∑ i ∈ Finset.range 0, weight i * f.val (extra i)) = _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  rw [hzero]
  have hscale : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hprod : Tendsto (fun k => scale k * (2 * M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul (tendsto_const_nhds (x := 2 * M))
  refine squeeze_zero_norm (fun k => ?_) hprod
  change ‖scale k * (∑ i ∈ Finset.range (m k), weight i * f.val (extra i))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scale_pos k)]
  apply mul_le_mul_of_nonneg_left _ (scale_pos k).le
  calc
    _ ≤ ∑ i ∈ Finset.range (m k), |weight i * f.val (extra i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m k), weight i * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_pos (weight_pos i)]
      exact mul_le_mul_of_nonneg_left (hb i) (weight_pos i).le
    _ ≤ 2 * M := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (weight_bound _) hM₀

/-- The dual of the second space has no countable cofinal family of compact sets. -/
theorem second_not_hemicompact : ¬ IsHemicompact (LpSpace (Pt ℕ)) := by
  rintro ⟨H, hH, hcover⟩
  choose m hm using fun k => escape (hH k) k
  obtain ⟨k, hk⟩ := hcover _ (tends_to_zero m).isCompact_insert_range
  exact hm k (hk (mem_insert_of_mem _ (mem_range_self k)))

private theorem transfer {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (h : IsHemicompact X) : IsHemicompact Z := by
  obtain ⟨K, hK, hc⟩ := h
  refine ⟨fun n => e '' K n, fun n => (hK n).image e.continuous, ?_⟩
  intro H hH
  obtain ⟨n, hn⟩ := hc _ (e.isCompact_preimage.mpr hH)
  refine ⟨n, fun x hx => ⟨e.symm x, hn ?_, e.apply_symm_apply x⟩⟩
  simpa only [mem_preimage, e.apply_symm_apply] using hx

/-- TBE-OP-0644. Homeomorphism of the pointwise function spaces does not suffice for
homeomorphism of their continuous linear duals endowed with pointwise convergence. -/
theorem not_cp_homeo_implies_lp_homeo : ¬ CpHomeoImpliesLpHomeo := by
  intro h
  obtain ⟨e⟩ := h (Pt Empty) (Pt ℕ) inferInstance inferInstance cp_equivalent
  exact second_not_hemicompact (transfer e first_hemicompact)

end TopologyByExample.OpenProblems.Solutions.TbeOp0644

end
end
end _Consolidated_030

-- Source: TbeOp3216/Core.lean
section _Consolidated_031

/-!
# Transfer of `κ`-pseudocompactness along uniform homeomorphisms of function spaces

Let `P` and `Q` be pseudocompact and let `Φ : C_p(P) ≃ C_p(Q)` be a bijection such that `Φ` and
its inverse are uniformly continuous for the uniformity of pointwise convergence. Using the finite
supports `supp Φ q ⊆ StoneCech P` of the points `q` of `StoneCech Q`, we show:

* `exists_isOpen_forall_inA_inter_nonempty`: if `supp Φ q` meets an open set `U`, then near `q`
  every member of the family `A_n` meets `U`;
* `isGδ_setOf_supp_inter_nonempty`: the points whose support meets a fixed open set form a
  `G_δ`-set;
* `exists_mem_supp_symm_and_mem_supp`: every point `x` of `StoneCech P` lies in the support of
  some point of the support of `x` with respect to `Φ.symm`;
* `gKappaMeets_of_uniform`: if every nonempty `G_κ`-subset of `StoneCech Q` meets `Q`, then every
  nonempty `G_κ`-subset of `StoneCech P` meets `P` (for infinite `κ`).

These follow M. Krupski, *On κ-pseudocompactess and uniform homeomorphisms of function spaces*,
arXiv:2211.13266 (read; a published version is listed as Results Math. 78 (2023), paper 154,
not read): Lemma 2.7, Proposition 2.8, Lemma 2.10 and the proof of Theorem 1.1. The arguments
are simplified here: the auxiliary sets `Y_n` of the paper (and its Lemma 2.2) are not used, so
the first two statements hold for every point and every `n`, and the `G_δ` description uses a
single intersection over `n`. The write-up and these simplifications are the agents'; the results
are Krupski's.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologyByExample.OpenProblems TopologyByExample.OpenProblems.TkachukCpVol4
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [PseudocompactSpace P] [PseudocompactSpace Q]

/-- Krupski, Lemma 2.7 (simplified): if the support of `q` meets an open set `U`, then on a
neighbourhood `V` of `q` every member of `A_n` meets `U`. -/
theorem exists_isOpen_forall_inA_inter_nonempty (Φ : CpSpace P ≃ CpSpace Q)
    (hΦ : IsPointwiseUniformContinuous Φ) {U : Set (StoneCech P)} (hU : IsOpen U) (n : ℕ)
    {q : StoneCech Q} (hq : (supp Φ q ∩ U).Nonempty) :
    ∃ V : Set (StoneCech Q), IsOpen V ∧ q ∈ V ∧
      ∀ q' ∈ V, ∀ A, InA Φ n q' A → (A ∩ U).Nonempty := by
  obtain ⟨x₀, hx₀S, hx₀U⟩ := hq
  obtain ⟨N, hN⟩ := inAny_supp Φ hΦ q
  set S := supp Φ q
  set C : Set (StoneCech P) := (U \ (S \ {x₀}))ᶜ with hC
  have hCc : IsClosed C :=
    (hU.sdiff ((supp_finite Φ hΦ q).sdiff).isClosed).isClosed_compl
  have hx₀C : x₀ ∉ C := by simp only [hC, mem_compl_iff, mem_sdiff, hx₀U, mem_singleton_iff,
      not_true_eq_false, and_false, not_false_eq_true, and_self]
  have hnot : ¬ InA Φ (N + n) q C := fun h => hx₀C (supp_subset_of_inAny ⟨_, h⟩ hx₀S)
  simp only [InA, hCc, true_and, not_forall, not_le] at hnot
  obtain ⟨f, g, hfg, hgt⟩ := hnot
  obtain ⟨u, hu, hu0, hu1, -⟩ := exists_urysohn hCc isClosed_singleton
    (disjoint_singleton_right.2 hx₀C)
  set H : StoneCech P → ℝ := fun x => ext f x + u x * (ext g x₀ - ext f x₀) with hH
  have hHc : Continuous H := (continuous_ext f).add (hu.mul continuous_const)
  set h := ofBeta hHc
  have hext : ext h = H := ext_ofBeta hHc
  have hHC : ∀ x ∈ C, H x = ext f x := fun x hx => by simp only [hH, hu0 hx, Pi.zero_apply,
      zero_mul, add_zero]
  -- on `S`, `ext h` is close to `ext g`
  have hS : ∀ x ∈ S, |ext h x - ext g x| < 1 := by
    intro x hx
    rw [hext]
    by_cases hxx : x = x₀
    · subst hxx
      simp only [hH, hu1 (mem_singleton x), Pi.one_apply, one_mul, add_sub_cancel, sub_self,
          abs_zero, zero_lt_one]
    · have hxC : x ∈ C := by simp only [hC, mem_compl_iff, mem_sdiff, hx, mem_singleton_iff, hxx,
        not_false_eq_true, and_self, not_true_eq_false, and_false]
      rw [hHC x hxC]
      exact hfg x hxC
  have h1 := hN.2 h g hS
  have hgt' : (n : ℝ) < |ext (Φ f) q - ext (Φ h) q| := by
    have := abs_sub_le (ext (Φ f) q) (ext (Φ h) q) (ext (Φ g) q)
    push_cast at hgt
    linarith
  refine ⟨{q' | (n : ℝ) < |ext (Φ f) q' - ext (Φ h) q'|},
    isOpen_lt continuous_const ((continuous_ext _).sub (continuous_ext _)).abs, hgt', ?_⟩
  intro q' hq' A hA
  by_contra hAU
  rw [not_nonempty_iff_eq_empty] at hAU
  have hAC : A ⊆ C := fun x hx hxC => by
    have : x ∈ A ∩ U := ⟨hx, hxC.1⟩
    rw [hAU] at this
    exact this
  have := hA.2 f h (fun x hx => by rw [hext, hHC x (hAC hx)]; simp)
  exact absurd hq' (not_lt.2 this)

/-- Krupski, Proposition 2.8 (simplified): for open `U ⊆ StoneCech P`, the set of points of
`StoneCech Q` whose support meets `U` is a `G_δ`-set. -/
theorem isGδ_setOf_supp_inter_nonempty (Φ : CpSpace P ≃ CpSpace Q)
    (hΦ : IsPointwiseUniformContinuous Φ) {U : Set (StoneCech P)} (hU : IsOpen U) :
    IsGδ {q : StoneCech Q | (supp Φ q ∩ U).Nonempty} := by
  set W : ℕ → Set (StoneCech Q) := fun m => {q' | ∃ V : Set (StoneCech Q), IsOpen V ∧ q' ∈ V ∧
    ∀ q'' ∈ V, ∀ A, InA Φ m q'' A → (A ∩ U).Nonempty} with hW
  have hWo : ∀ m, IsOpen (W m) := fun m => isOpen_iff_forall_mem_open.2 fun q' ⟨V, hV, hq'V, hVA⟩ =>
    ⟨V, fun q'' hq'' => ⟨V, hV, hq'', hVA⟩, hV, hq'V⟩
  convert IsGδ.iInter_of_isOpen hWo using 1
  ext q
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun hq m => exists_isOpen_forall_inA_inter_nonempty Φ hΦ hU m hq, fun hq => ?_⟩
  obtain ⟨N, hN⟩ := inAny_supp Φ hΦ q
  obtain ⟨V, -, hqV, hVA⟩ := hq N
  exact hVA q hqV _ hN

/-- Restricting the extension of `f` gives back `f`. -/
private theorem ofBeta_ext (f : CpSpace P) : ofBeta (continuous_ext f) = f :=
  Subtype.ext (funext fun x => ext_unit f x)

/-- Krupski, Lemma 2.10: every point `x` of `StoneCech P` lies in the support (for `Φ`) of some
point of its support for `Φ.symm`. -/
theorem exists_mem_supp_symm_and_mem_supp (Φ : CpSpace P ≃ CpSpace Q)
    (hΦ : IsPointwiseUniformContinuous Φ) (hΦ' : IsPointwiseUniformContinuous Φ.symm)
    (x : StoneCech P) : ∃ q ∈ supp Φ.symm x, x ∈ supp Φ q := by
  set T := supp Φ.symm x
  have hT : T.Finite := supp_finite Φ.symm hΦ' x
  obtain ⟨n', hn'⟩ := inAny_supp Φ.symm hΦ' x
  choose nq hnq using fun q => inAny_supp Φ hΦ q
  by_contra hcon
  push Not at hcon
  set F := ⋃ q ∈ T, supp Φ q
  have hF : IsClosed F := (hT.biUnion fun q _ => supp_finite Φ hΦ q).isClosed
  have hxF : x ∉ F := by simp only [F, mem_iUnion, not_exists]; exact hcon
  set M : ℕ := hT.toFinset.sup nq + 1
  have hM : ∀ q ∈ T, nq q + 1 ≤ M := fun q hq =>
    Nat.succ_le_succ (Finset.le_sup (f := nq) (hT.mem_toFinset.2 hq))
  obtain ⟨u, hu, hu0, hu1, -⟩ := exists_urysohn hF isClosed_singleton
    (disjoint_singleton_right.2 hxF)
  set c : ℝ := M * n' + 1
  have huc : Continuous fun p => c * u p := continuous_const.mul hu
  set f := ofBeta huc
  set g : CpSpace P := constCp 0
  have hf : ext f = fun p => c * u p := ext_ofBeta huc
  have hg : ext g = fun _ => 0 := ext_constCp 0
  -- `Φ f` and `Φ g` are close on `T`
  have hclose : ∀ q ∈ T, |ext (Φ f) q - ext (Φ g) q| ≤ nq q := fun q hq =>
    (hnq q).2 f g fun p hp => by
      have hpF : p ∈ F := mem_biUnion hq hp
      simp only [hf, hu0 hpF, Pi.zero_apply, mul_zero, hg, sub_self, abs_zero, zero_lt_one]
  have hMpos : (0 : ℝ) < M := by positivity
  set H : ℕ → StoneCech Q → ℝ := fun k q =>
    ext (Φ f) q + (k / M) * (ext (Φ g) q - ext (Φ f) q) with hH
  have hHc : ∀ k, Continuous (H k) := fun k =>
    (continuous_ext _).add (continuous_const.mul ((continuous_ext _).sub (continuous_ext _)))
  have hstep : ∀ k, |ext (Φ.symm (ofBeta (hHc (k + 1)))) x -
      ext (Φ.symm (ofBeta (hHc k))) x| ≤ n' := fun k =>
    hn'.2 _ _ fun q hq => by
      rw [ext_ofBeta, ext_ofBeta]
      have h1 : H (k + 1) q - H k q = (1 / M) * (ext (Φ g) q - ext (Φ f) q) := by
        simp only [hH]; push_cast; ring
      rw [h1, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
      have h2 : (nq q : ℝ) + 1 ≤ M := by exact_mod_cast hM q hq
      rw [one_div, inv_mul_lt_iff₀ hMpos, mul_one]
      linarith [hclose q hq]
  have htel : ∀ k, |ext (Φ.symm (ofBeta (hHc k))) x -
      ext (Φ.symm (ofBeta (hHc 0))) x| ≤ k * n' := by
    intro k
    induction k with
    | zero => simp only [sub_self, abs_zero, CharP.cast_eq_zero, zero_mul, Std.le_refl]
    | succ k ih =>
      have := abs_sub_le (ext (Φ.symm (ofBeta (hHc (k + 1)))) x)
        (ext (Φ.symm (ofBeta (hHc k))) x) (ext (Φ.symm (ofBeta (hHc 0))) x)
      push_cast
      linarith [hstep k]
  have h0 : ofBeta (hHc 0) = Φ f := by
    rw [← ofBeta_ext (Φ f)]; congr 1; funext q; simp only [hH, CharP.cast_eq_zero, zero_div,
        zero_mul, add_zero]
  have hMk : ofBeta (hHc M) = Φ g := by
    rw [← ofBeta_ext (Φ g)]; congr 1; funext q; simp only [hH]; field_simp; ring
  have := htel M
  rw [h0, hMk, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf, hg] at this
  have hc : (0 : ℝ) < c := by simp only [c]; positivity
  simp only [hu1 (mem_singleton x), Pi.one_apply, mul_one, zero_sub, abs_neg,
    abs_of_pos hc] at this
  linarith

/-- The finite subsets of `α` number at most `max ℵ₀ #α`. -/
private theorem mk_finset_le_max (α : Type) : #(Finset α) ≤ max ℵ₀ #α := by
  classical
  refine (Cardinal.mk_le_of_surjective (f := fun l : List α => l.toFinset) fun s =>
    ⟨s.toList, Finset.toList_toFinset s⟩).trans (Cardinal.mk_list_le_max α)

/-- Krupski, proof of Theorem 1.1: if `C_p(P)` and `C_p(Q)` are uniformly homeomorphic (for the
pointwise uniformity) and every nonempty `G_κ`-subset of `StoneCech Q` meets `Q`, then every
nonempty `G_κ`-subset of `StoneCech P` meets `P`. -/
theorem gKappaMeets_of_uniform (Φ : CpSpace P ≃ CpSpace Q)
    (hΦ : IsPointwiseUniformContinuous Φ) (hΦ' : IsPointwiseUniformContinuous Φ.symm)
    {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (hQ : GKappaMeets κ Q) : GKappaMeets κ P := by
  classical
  rintro G ⟨𝒰, h𝒰o, h𝒰κ, rfl⟩ ⟨x, hx⟩
  -- finite intersections of members of `𝒰`
  set W : Finset 𝒰 → Set (StoneCech P) := fun s => ⋂ U ∈ s, (U : Set (StoneCech P)) with hW
  have hWo : ∀ s, IsOpen (W s) := fun s =>
    isOpen_biInter_finset fun U _ => h𝒰o U U.property
  have hGW : ∀ s, ⋂₀ 𝒰 ⊆ W s := fun s p hp => mem_iInter₂.2 fun U _ => hp U U.property
  -- each preimage `K⁻¹(W s)` is a countable intersection of open sets
  have hT : ∀ s, ∃ e : ℕ → Set (StoneCech Q), (∀ k, IsOpen (e k)) ∧
      {q | (supp Φ q ∩ W s).Nonempty} = ⋂ k, e k := fun s => by
    obtain ⟨T, hTo, hTc, hTeq⟩ := isGδ_setOf_supp_inter_nonempty Φ hΦ (hWo s)
    obtain ⟨e, he⟩ := (hTc.insert univ).exists_eq_range (insert_nonempty _ _)
    refine ⟨e, fun k => ?_, ?_⟩
    · have : e k ∈ insert univ T := he ▸ mem_range_self k
      rcases this with h | h
      · rw [h]; exact isOpen_univ
      · exact hTo _ h
    · rw [hTeq, ← sInter_range, ← he, sInter_insert, univ_inter]
  choose e heo heq using hT
  set Gq := {q : StoneCech Q | (supp Φ q ∩ ⋂₀ 𝒰).Nonempty} with hGqdef
  have hGq : Gq = ⋂ s, ⋂ k, e s k := by
    ext q
    simp only [mem_iInter]
    constructor
    · intro hq s k
      have : q ∈ {q | (supp Φ q ∩ W s).Nonempty} :=
        hq.mono (inter_subset_inter_right _ (hGW s))
      rw [heq s] at this
      exact mem_iInter.1 this k
    · intro hq
      have hs : ∀ s, (supp Φ q ∩ W s).Nonempty := fun s => by
        have : q ∈ ⋂ k, e s k := mem_iInter.2 (hq s)
        rw [← heq s] at this
        exact this
      by_contra hne
      have hc : ∀ p ∈ supp Φ q, ∃ U : 𝒰, p ∉ (U : Set (StoneCech P)) := fun p hp => by
        have : p ∉ ⋂₀ 𝒰 := fun h => hne ⟨p, hp, h⟩
        simp only [mem_sInter, not_forall] at this
        obtain ⟨U, hU, hpU⟩ := this
        exact ⟨⟨U, hU⟩, hpU⟩
      choose c hc using hc
      have hfin := supp_finite Φ hΦ q
      set s : Finset 𝒰 :=
        hfin.toFinset.attach.image fun p => c p.val (hfin.mem_toFinset.1 p.property)
      obtain ⟨p, hp, hpW⟩ := hs s
      exact hc p hp (mem_iInter₂.1 hpW _ (Finset.mem_image.2
        ⟨⟨p, hfin.mem_toFinset.2 hp⟩, Finset.mem_attach _ _, rfl⟩))
  have hGqG : IsGKappa κ Gq := by
    refine ⟨range fun z : Finset 𝒰 × ℕ => e z.1 z.2, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact heo _ _
    · calc #(range fun z : Finset 𝒰 × ℕ => e z.1 z.2) ≤ #(Finset 𝒰 × ℕ) := Cardinal.mk_range_le
        _ = #(Finset 𝒰) * ℵ₀ := by simp only [Cardinal.mk_prod, Cardinal.lift_eq_id, id_eq,
            Cardinal.mk_eq_aleph0]
        _ ≤ κ * κ := mul_le_mul' ((mk_finset_le_max _).trans (max_le hκ h𝒰κ)) hκ
        _ = κ := Cardinal.mul_eq_self hκ
    · rw [hGq, sInter_range]
      ext q
      simp only [mem_iInter, Prod.forall]
  obtain ⟨q, -, hxq⟩ := exists_mem_supp_symm_and_mem_supp Φ hΦ hΦ' x
  obtain ⟨y, p, hpS, hpG⟩ := hQ Gq hGqG ⟨q, x, hxq, hx⟩
  obtain ⟨z, rfl⟩ := supp_unit_subset Φ hΦ y hpS
  exact ⟨z, hpG⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_031

-- Source: TbeOp0449/Rigid/Labels.lean
section _Consolidated_032

/-!
# Assigning labels at the first stage covering them

A proposed move to a different label that is reversed by another test is
impossible. If the destination was chosen earlier then the reverse test
excludes the source label. Otherwise the forward test excludes the height
assigned at this stage.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Cardinal Topology Function
namespace TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

variable (Q : Stage → ℕ → Code) (v : Stage → Choice)

private theorem first_choice :
    ∃ d : Bool → R → R, ∀ i t, t ∈ covers (Q i) (v i) →
      ∃ j ≤ i, t ∈ covers (Q j) (v j) ∧ ∀ b, d b t = (v j).height b t := by
  classical
  let S := fun t ↦ {i | t ∈ covers (Q i) (v i)}
  let d := fun b t ↦ if h : (S t).Nonempty then
    (v (wellFounded_lt.min _ h)).height b t else 0
  refine ⟨d, fun i t ht ↦ ?_⟩
  have hn : (S t).Nonempty := ⟨i, ht⟩
  exact ⟨_, WellFoundedLT.min_le (show i ∈ S t from ht), wellFounded_lt.min_mem _ hn,
    fun _ ↦ dite_eq_left hn⟩

/-- A pair of graphs meeting all cross tests and all tests with partial inverses. -/
theorem graph_tests :
    ∃ d : Bool → R → R, ∀ T : ℕ → Code, ∃ r : R,
      (∀ n b, ¬ Reads (T n) (atGraph d b r) (atGraph d (!b) r)) ∧
      ∀ n m b c t, Reads (T n) (atGraph d b r) (atGraph d c t) →
        Reads (T m) (atGraph d c t) (atGraph d b r) → r = t := by
  classical
  obtain ⟨Q, hQ⟩ := enumerate
  obtain ⟨v, hv, avoid⟩ := choose_all Q
  obtain ⟨d, hd⟩ := first_choice Q v
  refine ⟨d, fun T ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hQ T
  have at_i (b) : atGraph d b (v i).label = (v i).p b := by
    obtain ⟨j, hj, hm, he⟩ := hd i (v i).label (mem_insert _ _)
    have : j = i := hj.eq_or_lt.resolve_right (fun hlt ↦ avoid j i hlt (.inl hm))
    subst j
    rw [atGraph, he b, Choice.height, ite_eq_left rfl]
    rfl
  refine ⟨(v i).label, fun n b ↦ ?_, ?_⟩
  · rw [at_i, at_i]
    exact (hv i).1 n b
  intro n m b c t hx hy
  rw [at_i] at hx hy
  have hcov : t ∈ covers (Q i) (v i) :=
    .inr ⟨(n, b), congrArg Prod.fst hx.eq⟩
  obtain ⟨j, hj, ht, he⟩ := hd i t hcov
  rcases hj.eq_or_lt with rfl | hlt
  · by_contra hn
    have he' : d c t = (v j).other := by
      rw [he c, Choice.height, ite_eq_right (Ne.symm hn)]
    exact (hv j).2 n b ((congrArg Prod.snd hx.eq).trans he')
  exfalso
  apply avoid j i hlt
  right
  refine mem_iUnion.mpr ⟨(m, c), t, ht, ?_⟩
  have ey := congrArg Prod.fst hy.eq
  rw [atGraph, he c] at ey
  exact ey

end TopologyByExample.OpenProblems.Solutions.TbeOp0449.Rigid

end
end _Consolidated_032

-- Source: TbeOp3216.lean
section _Consolidated_033

/-!
# `l`-equivalence preserves `κ`-pseudocompactness (TBE-OP-3216)

Tkachuk's Open Problem 4.4.2 (*A `C_p`-Theory Problem Book: Functional Equivalencies*, 2016; the
book was not consulted, the wording is the catalogue's), recording a question of
A. V. Arhangel'skii (1998): for an infinite cardinal `κ`, if `X` is `κ`-pseudocompact and
`C_p(X)` and `C_p(Y)` are linearly homeomorphic, must `Y` be `κ`-pseudocompact? The answer is
yes. It follows from M. Krupski, *On κ-pseudocompactess and uniform homeomorphisms of function
spaces*, arXiv:2211.13266 (read; a published version is listed as Results Math. 78 (2023),
paper 154, not read), Theorem 1.1, which proves the same for uniform homeomorphisms of
function spaces; the paper's introduction states that this answers Arhangel'skii's question
and Tkachuk's Problem 4.4.2. A linear homeomorphism of function spaces is a uniform
homeomorphism (`areUEquivalent_of_areLEquivalent`).

Krupski, following Kennison, calls `X` `κ`-pseudocompact if every continuous image of `X` in
`ℝ^κ` is compact; the catalogue asks instead for compact images in all Tychonoff spaces of weight
at most `κ`. For infinite `κ` the two agree, since `ℝ^κ` is Tychonoff of weight `κ` and a
Tychonoff space of weight at most `κ` embeds into `[0,1]^κ ⊆ ℝ^κ`
(`exists_isEmbedding_pi_unitInterval`); the proof below works with the catalogue's form
directly.

The proof assembles:
* `pseudocompactSpace_of_isKappaPseudocompact`, `pseudocompactSpace_of_areLEquivalent`: both
  spaces are pseudocompact. For the second space Krupski cites Uspenskii's theorem that
  pseudocompactness is preserved by uniform homeomorphisms of function spaces; only the linear
  case is needed here, a classical fact, proved by a standard Baire category argument written by
  the agents.
* `gKappaMeets_of_isKappaPseudocompact`, `isKappaPseudocompact_of_gKappaMeets`: for infinite
  `κ`, `κ`-pseudocompactness amounts to every nonempty `G_κ`-subset of the Stone–Čech
  compactification meeting the space. This is Retta's theorem (Czechoslovak Math. J. 43 (1993),
  cited by Krupski; not read), extending Hewitt's characterization of pseudocompactness; the
  proofs here are the agents' own.
* `gKappaMeets_of_uniform`: Krupski's support argument (his Section 2), with the agents'
  simplifications described in `Supports.lean` and `Core.lean` (tuples in place of a Vietoris
  hyperspace, no compactness argument for the nonemptiness of the support, no auxiliary sets
  `Y_n`).

Nothing here is claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.TkachukCpVol4
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3216

/-- Open Problem 4.4.2 of Tkachuk's book has a positive answer: `l`-equivalence preserves
`κ`-pseudocompactness for every infinite cardinal `κ` (a consequence of Krupski's theorem for
uniform homeomorphisms). -/
theorem proved : LEquivPreservesKappaPseudocompact := by
  intro X Y _ _ κ _ _ hκ hXY hX
  have : PseudocompactSpace X := pseudocompactSpace_of_isKappaPseudocompact hκ hX
  have : PseudocompactSpace Y := pseudocompactSpace_of_areLEquivalent hXY
  obtain ⟨e, he, he'⟩ := areUEquivalent_of_areLEquivalent hXY
  refine isKappaPseudocompact_of_gKappaMeets hκ ?_
  exact gKappaMeets_of_uniform e.symm he' (by simpa only [Equiv.symm_symm] using he) hκ
    (gKappaMeets_of_isKappaPseudocompact hκ hX)

end TopologyByExample.OpenProblems.Solutions.TbeOp3216

end
end _Consolidated_033
