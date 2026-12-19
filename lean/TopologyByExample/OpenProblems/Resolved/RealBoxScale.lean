/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.FrontierMined.Questions
public import TopologyByExample.Theorems.MengerNotHurewicz
import TopologyByExample.Theorems.Paracompactness
import TopologyByExample.Crosswalk.AssertDecl

/-!
# The countable real box product under 𝔟 = 𝔡

The positive result for locally compact metric factors under this hypothesis is reported
in M. E. Rudin, *Some Conjectures*, Open Problems in Topology (1990), §VII, p. 191.
Here we give a direct proof for the real line.

For each function on the naturals, group sequences according to whether their coordinate
distances times the corresponding weights are eventually bounded. A dominating scale makes
these clopen partitions successively finer. For a given cover, stop at the first level at
which a class has a countable subcover. The resulting partition allows the countable
refinements on its pieces to be combined into a locally finite refinement.

This file was written by Codex (OpenAI's GPT-6 model) working under the direction of
Evgenii Pavlov.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Cardinal
open TopologyByExample.CardinalCharacteristics

namespace TopologyByExample.BoxRealPower

/-- The class of sequences whose coordinate distances from `x`, weighted by `f + 1`,
are eventually bounded. -/
def weightedClass (f : ℕ → ℕ) (x : Space) : Set Space :=
  {y | ∃ C : ℝ, ∀ᶠ n in atTop, dist (y.coord n) (x.coord n) * (f n + 1 : ℝ) ≤ C}

variable {f g : ℕ → ℕ} {x y : Space}

/-- Every sequence belongs to its class. -/
theorem mem_weightedClass (f : ℕ → ℕ) (x : Space) : x ∈ weightedClass f x :=
  ⟨0, Eventually.of_forall fun _ ↦ by rw [dist_self, zero_mul]⟩

/-- Membership in a common class is symmetric. -/
theorem weightedClass_symm (h : y ∈ weightedClass f x) : x ∈ weightedClass f y := by
  obtain ⟨C, hc⟩ := h
  exact ⟨C, hc.mono fun n hn ↦ by rw [dist_comm]; exact hn⟩

/-- Increasing the weights eventually refines the partition. -/
theorem weightedClass_subset (hfg : f ≤ᶠ[atTop] g) (hy : y ∈ weightedClass f x) :
    weightedClass g y ⊆ weightedClass f x := by
  obtain ⟨B, hB⟩ := hy
  rintro z ⟨C, hC⟩
  refine ⟨C + B, ?_⟩
  filter_upwards [hfg, hB, hC] with n hn hb hc
  have hle : (f n : ℝ) + 1 ≤ g n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  apply le_trans (mul_le_mul_of_nonneg_right (dist_triangle _ (y.coord n) _) (by positivity))
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hle dist_nonneg).trans hc) hb

/-- Moving the centre inside a class leaves it unchanged. -/
theorem weightedClass_eq (h : y ∈ weightedClass f x) : weightedClass f y = weightedClass f x :=
  Subset.antisymm (weightedClass_subset EventuallyLE.rfl h)
    (weightedClass_subset EventuallyLE.rfl (weightedClass_symm h))

/-- Each class contains a box around each of its points. -/
theorem isOpen_weightedClass (f : ℕ → ℕ) (x : Space) : IsOpen (weightedClass f x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  rw [← weightedClass_eq hy]
  let U (n : ℕ) := Metric.ball (y.coord n) (1 / (f n + 1 : ℝ))
  have hU : IsOpen (box U) := isOpen_box fun _ ↦ Metric.isOpen_ball
  have hmem : y ∈ box U := fun n ↦ Metric.mem_ball_self (by positivity)
  apply mem_of_superset (hU.mem_nhds hmem)
  exact fun z hz ↦ ⟨1, Eventually.of_forall fun n ↦
    ((lt_div_iff₀ (by positivity)).mp (Metric.mem_ball.mp (hz n))).le⟩

/-- The classes are clopen, since each complementary point has its own open class. -/
theorem isClopen_weightedClass (f : ℕ → ℕ) (x : Space) : IsClopen (weightedClass f x) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_weightedClass _ _⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply mem_of_superset ((isOpen_weightedClass f y).mem_nhds (mem_weightedClass f y))
  intro z hz hzx
  apply hy
  rw [← weightedClass_eq hzx, weightedClass_eq hz]
  exact mem_weightedClass _ _

/-- A dominating family of weights refines each open set containing an eventual-equality
class. Choose weights growing fast enough to absorb any fixed bound. -/
theorem exists_weightedClass_subset {ι : Type} {s : ι → ℕ → ℕ}
    (hs : IsDominating (range s)) {U : Set Space} (hu : IsOpen U)
    (hx : {y | EventuallyEqual x y} ⊆ U) : ∃ a, weightedClass (s a) x ⊆ U := by
  obtain ⟨W, hw, hxw, hsub⟩ := exists_eventualBox_subset hu hx
  choose ε hpos hball using fun n ↦ Metric.isOpen_iff.mp (hw n) _ (hxw n)
  choose k hk using fun n : ℕ ↦ exists_nat_gt ((n : ℝ) / ε n)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hs k
  refine ⟨a, fun y hy ↦ hsub ?_⟩
  obtain ⟨C, hc⟩ := hy
  have hev : ∀ᶠ n in atTop, y.coord n ∈ W n := by
    have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)
    filter_upwards [ha, hc, hlarge]
      with n hn hb hC
    have hlt : (n : ℝ) / ε n < s a n + 1 :=
      (hk n).trans_le (by exact_mod_cast hn.trans (Nat.le_succ _))
    apply hball n
    rw [Metric.mem_ball, ← mul_lt_mul_iff_left₀ (show 0 < (s a n : ℝ) + 1 by positivity)]
    exact hb.trans_lt (hC.trans ((div_lt_iff₀' (hpos n)).mp hlt))
  exact eventually_atTop.1 hev


/-- Stop at the first class about each point that satisfies the prescribed property.
For increasing weights, two such classes are either equal or disjoint. -/
theorem disjoint_classes {s : BoundingIndex → ℕ → ℕ}
    (hs : ∀ a b, a < b → ∀ᶠ n in atTop, s a n < s b n)
    (P : Set Space → Prop) (hP : ∀ x, ∃ a, P (weightedClass (s a) x)) :
    ∃ ι : Type, ∃ C : ι → Set Space, (∀ i, IsClopen (C i)) ∧
      (⋃ i, C i) = univ ∧ (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ ∀ i, P (C i) := by
  have hmin : ∀ x, ∃ a, P (weightedClass (s a) x) ∧
      ∀ b, P (weightedClass (s b) x) → ¬ b < a :=
    fun x ↦ wellFounded_lt.has_min {a | P (weightedClass (s a) x)} (hP x)
  choose a ha hm using hmin
  let B (x : Space) := weightedClass (s (a x)) x
  have hle : ∀ x y z, z ∈ B x → z ∈ B y → a x ≤ a y := by
    intro x y z hx hy
    by_contra! h
    have hx' : x ∈ weightedClass (s (a y)) y :=
      weightedClass_subset ((hs _ _ h).mono fun _ hn ↦ hn.le) hy (weightedClass_symm hx)
    exact hm x (a y) ((weightedClass_eq hx').symm ▸ ha y) h
  refine ⟨range B, Subtype.val, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact isClopen_weightedClass _ _
  · exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨⟨B x, mem_range_self x⟩, mem_weightedClass _ _⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    refine disjoint_left.mpr fun z hx hy ↦ h (Subtype.ext ?_)
    have he : a x = a y := le_antisymm (hle x y z hx hy) (hle y x z hy hx)
    change B x = B y
    exact (weightedClass_eq hx).symm.trans ((congrArg (fun i ↦ weightedClass (s i) z) he).trans
      (weightedClass_eq hy))
  · rintro ⟨_, x, rfl⟩
    exact ha x

/-- Any open cover of the box product admits a partition into clopen sets, each covered
by countably many of the original open sets, given an increasing dominating scale. -/
theorem clopen_countable_subcovers {s : BoundingIndex → ℕ → ℕ}
    (hs : ∀ a b, a < b → ∀ᶠ n in atTop, s a n < s b n) (hd : IsDominating (range s))
    (U : Space → Set Space) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ ι : Type, ∃ C : ι → Set Space, (∀ i, IsClopen (C i)) ∧ (⋃ i, C i) = univ ∧
      (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ ∀ i, ∃ e : ℕ → Space, C i ⊆ ⋃ n, U (e n) := by
  apply disjoint_classes hs (fun C ↦ ∃ e : ℕ → Space, C ⊆ ⋃ n, U (e n))
  intro x
  obtain ⟨e, he⟩ := (isLindelof_eventualClass x).indexed_countable_subcover U hU
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hxU y⟩)
  obtain ⟨a, ha⟩ := exists_weightedClass_subset hd (isOpen_iUnion fun _ ↦ hU _) he
  exact ⟨a, e, ha⟩

/-- A dominating scale gives paracompactness of the real box product. -/
theorem paracompact_of_scale {s : BoundingIndex → ℕ → ℕ}
    (hs : ∀ a b, a < b → ∀ᶠ n in atTop, s a n < s b n) (hd : IsDominating (range s)) :
    ParacompactSpace Space := by
  have : CompletelyRegularSpace Space := completelyRegular
  constructor
  intro ι U hU hcov
  choose i hi using iUnion_eq_univ_iff.mp hcov
  choose W hw hw' using fun x ↦ (hasBasis_opens_closure x).mem_iff.mp
    ((hU (i x)).mem_nhds (hi x))
  obtain ⟨J, C, hc, hcover, hpair, hseq⟩ := clopen_countable_subcovers hs hd W
    (fun x ↦ (hw x).2) (fun x ↦ (hw x).1)
  choose e he using hseq
  choose V hv hv' hfin href using fun j ↦ clopen_countable_shrinking_refinement (hc j)
    (W ∘ e j) (U ∘ i ∘ e j) (fun _ ↦ (hw _).2) (fun _ ↦ hU _) (fun _ ↦ hw' _) (he j)
  refine ⟨J × ℕ, fun p ↦ V p.1 p.2, fun p ↦ hv p.1 p.2, ?_, ?_, ?_⟩
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover x
    obtain ⟨n, hn⟩ := mem_iUnion.mp ((hv' j).symm ▸ hj)
    exact ⟨(j, n), hn⟩
  · exact locallyFinite_of_disjoint_pieces C (fun j ↦ (hc j).isOpen) hcover hpair V hfin
      fun j n ↦ (href j n).trans inter_subset_left
  · exact fun p ↦ ⟨i (e p.1 p.2), (href p.1 p.2).trans inter_subset_right⟩

/-- Under 𝔟 = 𝔡 the real box product is paracompact. -/
theorem paracompact_of_b_eq_d (h : boundingNumber = dominatingNumber) :
    ParacompactSpace Space := by
  obtain ⟨_, _, hs, hd⟩ := exists_increasing_dominating_scale h
  exact paracompact_of_scale hs hd

/-- Under 𝔟 = 𝔡 the real box product is normal. -/
theorem normal_of_b_eq_d (h : boundingNumber = dominatingNumber) : NormalSpace Space := by
  have : T2Space Space := T2Space.of_injective_continuous (fun _ _ he ↦ Space.ext he)
    continuous_toProduct
  have : ParacompactSpace Space := paracompact_of_b_eq_d h
  infer_instance

end TopologyByExample.BoxRealPower

namespace TopologyByExample.OpenProblems.Resolved.RealBoxScale

open TopologyByExample.OpenProblems.FrontierMined

/-- If 𝔡 is the least uncountable cardinal, 𝔟 must equal it. -/
theorem b_eq_d (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    CardinalCharacteristics.boundingNumber = CardinalCharacteristics.dominatingNumber :=
  le_antisymm boundingNumber_le_dominatingNumber (h.symm ▸ aleph_one_le_boundingNumber)

/-- TBE-OP-0095, positive consistency direction, including the random real model. -/
theorem paracompact (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    RealBoxProductParacompact :=
  BoxRealPower.paracompact_of_b_eq_d (b_eq_d h)

/-- TBE-OP-0062, positive consistency direction, including the random real model. -/
theorem normal (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    RealBoxProductNormal :=
  BoxRealPower.normal_of_b_eq_d (b_eq_d h)

/-- TBE-OP-4942 follows since every locally finite refinement is point finite. -/
theorem metacompact (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    BoxRealPowerMetacompact := by
  have : ParacompactSpace BoxRealPower.Space := paracompact h
  exact metacompactSpace_of_paracompactSpace

/-- TBE-OP-4943 follows by restricting to countable open covers. -/
theorem countablyParacompact (h : CardinalCharacteristics.dominatingNumber = ℵ₁) :
    BoxRealPowerCountablyParacompact := by
  have : ParacompactSpace BoxRealPower.Space := paracompact h
  exact CountablyParacompactSpace.of_paracompactSpace

assert_standard_axioms paracompact
assert_standard_axioms normal
assert_standard_axioms metacompact
assert_standard_axioms countablyParacompact

end TopologyByExample.OpenProblems.Resolved.RealBoxScale
