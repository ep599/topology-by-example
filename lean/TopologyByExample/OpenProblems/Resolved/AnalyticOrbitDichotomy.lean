/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.RecentProgress2
import TopologyByExample.Crosswalk.AssertDecl
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# An analytic equivalence relation outside both alternatives of TBE-OP-0374

We formalize the counterexample recorded in the catalogue following
Lucas Wiman's report in issue #46. The result concerns the catalogue's
unrestricted analytic statement. We have not verified the wording of
Solecki's Question 2.22(b).
Collapse a single analytic non-Borel subset of Cantor space. The non-Borel
class rules out reductions to Polish group orbits. For the other direction,
the finite bit flips of a generic binary sequence approximate its complement.
A Borel reduction must send the two sequences to distinct classes, yet
continuity along those flips forces equality of their images.

This file was written by Codex (OpenAI's GPT-6) under the direction of Evgenii Pavlov.
-/

noncomputable section
namespace TopologyByExample.OpenProblems.Resolved.AnalyticOrbitDichotomy

open Set Filter Function Topology TopologicalSpace MeasureTheory RecentProgress2

private abbrev C := ℕ → Bool
private abbrev W := ℕ → ℕ

/-- Read an analytic set using the continuous parametrization in the problem. -/
private theorem to_catalogue {X : Type} [TopologicalSpace X] {A : Set X}
    (h : AnalyticSet A) : IsAnalyticSet A := by
  obtain ⟨Y, t, hp, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp h
  cases isEmpty_or_nonempty Y
  · exact Or.inl (range_eq_empty f)
  · obtain ⟨u, hu, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    exact Or.inr ⟨f ∘ u, hf.comp hu, hs.range_comp f⟩

/-- A universal open set codes arbitrary open subsets using one bit per basis element. -/
private theorem universalOpen :
    ∃ U : Set (C × (C × W)), IsOpen U ∧
      ∀ V : Set (C × W), IsOpen V → ∃ x : C, ∀ p, (x, p) ∈ U ↔ p ∈ V := by
  classical
  let B := countableBasis (C × W)
  obtain ⟨b, hb⟩ := exists_injective_nat (↥B)
  let U : Set (C × (C × W)) :=
    ⋃ s : B, {x : C | x (b s) = true} ×ˢ s.val
  refine ⟨U, isOpen_iUnion fun s ↦ ?_, ?_⟩
  · exact ((isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply (A := fun _ : ℕ ↦ Bool) (b s))).prod
      (isOpen_of_mem_countableBasis s.property)
  · intro V hV
    refine ⟨fun n ↦ decide (∃ s : B, b s = n ∧ s.val ⊆ V), fun p ↦ ?_⟩
    constructor
    · intro h
      obtain ⟨s, hs, hp⟩ := mem_iUnion.mp h
      obtain ⟨t, ht, hsub⟩ := of_decide_eq_true hs
      have hts := hb ht
      rw [hts] at hsub
      exact hsub hp
    · intro hp
      obtain ⟨s, hs, hps, hsub⟩ := (isBasis_countableBasis _).isOpen_iff.mp hV p hp
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, decide_eq_true ⟨⟨s, hs⟩, rfl, hsub⟩, hps⟩

/-- Diagonalize against all projections of closed subsets of Cantor times Baire space. -/
private theorem analytic_nonborel : ∃ A : Set C, AnalyticSet A ∧ ¬ MeasurableSet A := by
  have : PolishSpace C := {}
  have : PolishSpace (C × W) := {}
  obtain ⟨U, hU, hu⟩ := universalOpen
  let F := {p : C × W | (p.1, p) ∉ U}
  have hc : IsClosed F := hU.isClosed_compl.preimage (continuous_fst.prodMk continuous_id)
  let A := Prod.fst '' F
  refine ⟨A, hc.analyticSet.image_of_continuous continuous_fst, fun h ↦ ?_⟩
  have hp : ∃ D : Set (C × W), IsClosed D ∧ Prod.fst '' D = Aᶜ := by
    have ha : AnalyticSet Aᶜ := h.compl.analyticSet
    rcases to_catalogue ha with he | ⟨f, hf, he⟩
    · exact ⟨∅, isClosed_empty, by rw [image_empty, he]⟩
    · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
      rw [← he]
      ext x
      exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p.2, (Eq.symm hp).trans hpx⟩,
        fun ⟨w, hw⟩ ↦ ⟨(x, w), hw.symm, rfl⟩⟩
  obtain ⟨D, hd, hdA⟩ := hp
  obtain ⟨x, hx⟩ := hu Dᶜ hd.isOpen_compl
  have he : x ∈ A ↔ x ∈ Aᶜ := by
    rw [← hdA]
    have hdiag (w : W) : (x, w) ∈ F ↔ (x, w) ∈ D := by
      simp only [F, mem_ofPred_eq, hx, mem_compl_iff, not_not]
    constructor
    · rintro ⟨⟨y, w⟩, h, rfl⟩
      exact ⟨(y, w), (hdiag w).mp h, rfl⟩
    · rintro ⟨⟨y, w⟩, h, rfl⟩
      exact ⟨(y, w), (hdiag w).mpr h, rfl⟩
  exact iff_not_self he

/-- Reading the catalogue's Borel condition with the Borel σ-algebras. -/
private theorem measurable_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (h : IsBorelMap f) : Measurable f :=
  measurable_of_isOpen fun U hU ↦ h U hU {s | MeasurableSet s}
    (fun _ hs ↦ hs.measurableSet) (fun _ hs ↦ MeasurableSet.compl hs)
    (fun _ hs ↦ MeasurableSet.iUnion hs)

/-- Flip the bits at any fixed collection of indices. -/
private def flipBits (P : ℕ → Prop) [DecidablePred P] : C ≃ₜ C where
  toFun x n := if P n then !(x n) else x n
  invFun x n := if P n then !(x n) else x n
  left_inv x := by funext n; by_cases hn : P n <;> simp [hn]
  right_inv x := by funext n; by_cases hn : P n <;> simp [hn]
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : P i
    · simp only [hi, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
    · simpa only [hi, ↓reduceIte] using (continuous_apply (A := fun _ : ℕ ↦ Bool) i)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : P i
    · simp only [hi, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
    · simpa only [hi, ↓reduceIte] using (continuous_apply (A := fun _ : ℕ ↦ Bool) i)

private def neg := flipBits (fun _ ↦ True)
private def partialFlip (n : ℕ) := flipBits (· < n)

/-- A Borel property holding of the complement holds for all sufficiently long
initial flips of a generic sequence. -/
private theorem flip_residual {s : Set C} (hs : MeasurableSet s) :
    ∀ᶠ x in residual C, neg x ∈ s → ∀ᶠ n in atTop, partialFlip n x ∈ s := by
  obtain ⟨U, ho, h⟩ := hs.residualEq_isOpen
  have he (e : C ≃ₜ C) : ∀ᶠ x in residual C, e x ∈ s ↔ e x ∈ U :=
    (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      h
  have hall : ∀ᶠ x in residual C, ∀ n, partialFlip n x ∈ s ↔ partialFlip n x ∈ U :=
    eventually_countable_forall.mpr fun n ↦ he (partialFlip n)
  filter_upwards [he neg, hall] with x hx hx' hxs
  have ht : Tendsto (fun n ↦ partialFlip n x) atTop (𝓝 (neg x)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [partialFlip, neg, flipBits, hn]
  exact (ht.eventually (ho.mem_nhds (hx.mp hxs))).mono fun n hn ↦ (hx' n).mpr hn

/-- Collapse one class and leave the other points as singletons. -/
private def collapse (A : Set C) (x y : C) : Prop := x = y ∨ x ∈ A ∧ y ∈ A

/-- Eventual equality cannot be reduced to a relation with a single exceptional class. -/
private theorem no_reduction (A : Set C) : ¬ IsBorelReducible equivE1 (collapse A) := by
  rintro ⟨f, hf, hr⟩
  let j (x : C) (n : ℕ) (_ : ℕ) := x n
  let g := f ∘ j
  have hj : Continuous j := continuous_pi fun n ↦ continuous_pi fun _ ↦ continuous_apply n
  have hg : Measurable g := (measurable_map hf).comp hj.measurable
  have h : ∀ᶠ x in residual C, g x ∉ A → g x = g (neg x) := by
    have hbit : ∀ᶠ x in residual C, ∀ i b, g (neg x) i = b →
        ∀ᶠ n in atTop, g (partialFlip n x) i = b := by
      apply eventually_countable_forall.mpr
      intro i
      apply eventually_countable_forall.mpr
      intro b
      exact flip_residual (((measurable_pi_apply i).comp hg) (measurableSet_singleton b))
    filter_upwards [hbit] with x hx ha
    funext i
    obtain ⟨n, hn⟩ := (hx i _ rfl).exists
    have hrel : equivE1 (j x) (j (partialFlip n x)) := by
      refine ⟨n, fun m hm ↦ ?_⟩
      simp [j, partialFlip, flipBits, not_lt.mpr hm]
    have he : g x = g (partialFlip n x) := ((hr _ _).mp hrel).resolve_right fun h ↦ ha h.1
    exact (congrFun he i).trans hn
  have : (residual C).NeBot :=
    forall_mem_nonempty_iff_neBot.mp fun _ he ↦ (dense_of_mem_residual he).nonempty
  obtain ⟨x, hx, hy⟩ := (h.and
    ((tendsto_residual_of_isOpenMap neg.continuous neg.isOpenMap).eventually h)).exists
  have hne : ¬ equivE1 (j x) (j (neg x)) := by
    rintro ⟨n, hn⟩
    have := congrFun (hn n le_rfl) 0
    simp [j, neg, flipBits] at this
  apply hne
  apply (hr _ _).mpr
  change collapse A (g x) (g (neg x))
  by_cases ha : g x ∈ A
  · by_cases hb : g (neg x) ∈ A
    · exact Or.inr ⟨ha, hb⟩
    · have hd : neg (neg x) = x := by funext n; simp [neg, flipBits]
      exact Or.inl ((hy hb).trans (congrArg g hd)).symm
  exact Or.inl (hx ha)

open Metric Bornology

/-- For a continuous map from a Polish space which takes open sets to sets with
open saturation, every basic open image has a Borel trace in the range. -/
private theorem trace {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Continuous f) (hs : ∀ U : Set X, IsOpen U → IsOpen (f ⁻¹' (f '' U)))
    {U : Set X} (ho : IsOpen U) :
    ∃ D : Set Y, MeasurableSet D ∧ D ⊆ closure (f '' U) ∧
      ∀ x : X, f x ∈ D ↔ f x ∈ f '' U := by
  have hdis : Disjoint (f '' U) (f '' (f ⁻¹' (f '' U))ᶜ) := by
    refine disjoint_left.mpr ?_
    rintro _ h ⟨x, hx, rfl⟩
    exact hx h
  obtain ⟨D, hd, he, hm⟩ := (ho.analyticSet_image hf).measurablySeparable
    ((hs U ho).isClosed_compl.analyticSet.image_of_continuous hf) hdis
  refine ⟨D ∩ closure (f '' U), hm.inter isClosed_closure.measurableSet, inter_subset_right,
    fun x ↦ ⟨fun hx ↦ ?_, fun hu ↦ ⟨hd hu, subset_closure hu⟩⟩⟩
  by_contra hn
  exact disjoint_left.mp he ⟨x, hn, rfl⟩ hx.1

/-- The Borel trace tests for a point in the range can be refined to arbitrarily
small diameter. Conversely, an infinite chain of such refinements gives a
preimage by completeness. -/
private theorem measurable_range {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Continuous f) (hs : ∀ U : Set X, IsOpen U → IsOpen (f ⁻¹' (f '' U))) :
    MeasurableSet (range f) := by
  classical
  let := upgradeIsCompletelyMetrizable X
  let B := countableBasis X
  choose P hm hcl ht using fun s : B ↦ trace hf hs (isOpen_of_mem_countableBasis s.property)
  obtain ⟨r, _, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let refines (n : ℕ) (s t : B) : Prop := t.val ⊆ s.val ∧
    IsBounded (closure t.val) ∧ diam (closure t.val) ≤ r n
  let D : Set Y := (⋃ s, P s) ∩ ⋂ (s : B) (n : ℕ),
    ((P s)ᶜ ∪ ⋃ (t : B) (_ : refines n s t), P t)
  suffices range f = D by
    rw [this]
    exact (MeasurableSet.iUnion hm).inter (MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun _ ↦ (hm s).compl.union (MeasurableSet.iUnion fun t ↦
        MeasurableSet.iUnion fun _ ↦ hm t))
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, hx, _⟩ := (isBasis_countableBasis X).isOpen_iff.mp isOpen_univ x trivial
    refine ⟨mem_iUnion.mpr ⟨⟨u, hu⟩, (ht _ x).mpr ⟨x, hx, rfl⟩⟩, mem_iInter₂.mpr ?_⟩
    intro s n
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨z, hz, he⟩ := (ht s x).mp (not_not.mp h)
    have ho := (isOpen_of_mem_countableBasis s.property).inter
      (isOpen_ball (x := z) (ε := r n / 2))
    obtain ⟨t, htB, hzt, hsub⟩ := (isBasis_countableBasis X).isOpen_iff.mp ho z
      ⟨hz, mem_ball_self (half_pos (hr n))⟩
    have hc : closure t ⊆ closedBall z (r n / 2) :=
      closure_minimal (hsub.trans (inter_subset_right.trans ball_subset_closedBall))
        isClosed_closedBall
    have hd : diam (closure t) ≤ r n := by
      simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
        diam_le_of_subset_closedBall (half_pos (hr n)).le hc
    exact mem_iUnion₂.mpr ⟨⟨t, htB⟩,
      ⟨hsub.trans inter_subset_left, isBounded_closedBall.subset hc, hd⟩,
      (ht _ x).mpr ⟨z, hzt, he⟩⟩
  · rintro y ⟨hy, hy'⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hy
    let I := {t : B // y ∈ P t}
    have step (n : ℕ) (a : I) : ∃ t : I, refines n a.val t.val := by
      have h := (mem_iInter₂.mp hy' a.val n).resolve_left (not_not.mpr a.property)
      obtain ⟨t, hrt, hyt⟩ := mem_iUnion₂.mp h
      exact ⟨⟨t, hyt⟩, hrt⟩
    let next (n : ℕ) (a : I) := (step n a).choose
    let u : ℕ → I := Nat.rec ⟨s, hs⟩ next
    let V (n : ℕ) : Set X := (u (n + 1)).val.val
    have hstep (n : ℕ) : refines n (u n).val (u (n + 1)).val :=
      (step n (u n)).choose_spec
    have hanti : Antitone V := antitone_nat_of_succ_le fun n ↦ (hstep (n + 1)).1
    have hb (n : ℕ) : IsBounded (closure (V n)) := (hstep n).2.1
    have hd (n : ℕ) : diam (closure (V n)) ≤ r n := (hstep n).2.2
    have hfinite (N : ℕ) : (⋂ n ≤ N, closure (V n)).Nonempty := by
      obtain ⟨z, hz⟩ := nonempty_of_mem_countableBasis (u (N + 1)).val.property
      exact ⟨z, mem_iInter₂.mpr fun _ hn ↦ subset_closure (hanti hn hz)⟩
    obtain ⟨x, hx⟩ := Metric.nonempty_iInter_of_nonempty_biInter
      (fun _ ↦ isClosed_closure) hb hfinite
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr0
        (fun _ ↦ diam_nonneg) hd)
    refine ⟨x, ?_⟩
    by_contra hne
    obtain ⟨L, R, hl, hR, hxl, hyr, hdis⟩ := t2_separation hne
    obtain ⟨δ, hδ, hL⟩ := Metric.mem_nhds_iff.mp ((hl.preimage hf).mem_nhds hxl)
    obtain ⟨n, hn⟩ := (hr0.eventually (gt_mem_nhds hδ)).exists
    have hsub : f '' V n ⊆ L := by
      rintro _ ⟨z, hz, rfl⟩
      exact hL (((dist_le_diam_of_mem (hb n) (subset_closure hz) (mem_iInter.mp hx n)).trans
        (hd n)).trans_lt hn)
    have hyc : y ∈ closure (f '' V n) := hcl _ (u (n + 1)).property
    exact disjoint_left.mp (hdis.closure_left hR) (closure_mono hsub hyc) hyr

/-- Each orbit of a Polish group is Borel. Saturation under the orbit map is
open since translating two elements in the same fibre on the left keeps their
images equal. -/
private theorem orbit_borel {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {act : G → Y → Y} (ha : IsContinuousAction act) (x : Y) :
    MeasurableSet {y | orbitEquiv act x y} := by
  let f (g : G) := act g x
  have hf : Continuous f := ha.1.comp (continuous_id.prodMk continuous_const)
  change MeasurableSet (range f)
  apply measurable_range hf
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro g ⟨h, hh, he⟩
  have hc : Continuous fun k : G ↦ k * g⁻¹ * h :=
    (continuous_id.mul continuous_const).mul continuous_const
  have hm : g * g⁻¹ * h ∈ U := by simpa using hh
  filter_upwards [(hU.preimage hc).mem_nhds hm] with k hk
  refine ⟨k * g⁻¹ * h, hk, ?_⟩
  change act _ x = act k x
  change act h x = act g x at he
  rw [ha.2.2, he, ← ha.2.2, inv_mul_cancel_right]

/-- The graph of the collapsed relation is the union of the diagonal and a
product of analytic sets. -/
private theorem analytic_graph {A : Set C} (ha : AnalyticSet A) :
    IsAnalyticSet {p : C × C | collapse A p.1 p.2} := by
  have : PolishSpace (C × C) := {}
  let D := {p : C × C | p.1 = p.2}
  let P (b : Bool) : C × C → C := if b then Prod.fst else Prod.snd
  have hp (b : Bool) : Continuous (P b) := by
    cases b
    · exact continuous_snd
    · exact continuous_fst
  let T (b : Bool) : Set (C × C) := if b then D else ⋂ i, P i ⁻¹' A
  have ht (b : Bool) : AnalyticSet (T b) := by
    cases b
    · exact AnalyticSet.iInter fun i ↦ ha.preimage (hp i)
    · exact (isClosed_eq continuous_fst continuous_snd).analyticSet
  have he : {p : C × C | collapse A p.1 p.2} = ⋃ b, T b := by
    ext p
    simp [T, P, D, collapse, Bool.forall_bool, Bool.exists_bool, or_comm, and_comm]
  rw [he]
  exact to_catalogue (AnalyticSet.iUnion ht)

/-- TBE-OP-0374 fails for analytic equivalence relations with unrestricted classes. -/
public theorem disproved : ¬ KechrisLouveauE1DichotomyAnalyticEquivalenceRelations := by
  intro h
  obtain ⟨A, ha, hn⟩ := analytic_nonborel
  have he : Equivalence (collapse A) := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro _ _ (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rintro _ _ _ (rfl | ⟨hx, hy⟩) hz
      · exact hz
      rcases hz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
  obtain ⟨G, Y, g, t, u, act, hg, hG, hY, hact, f, hf, hr⟩ :=
    (h C (collapse A) {} he (analytic_graph ha)).resolve_left (no_reduction A)
  obtain ⟨x, hx⟩ : A.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ hn (h ▸ MeasurableSet.empty)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have heq : A = f ⁻¹' {y | orbitEquiv act (f x) y} := by
    ext z
    change z ∈ A ↔ orbitEquiv act (f x) (f z)
    rw [← hr]
    exact ⟨fun hz ↦ Or.inr ⟨hx, hz⟩, fun h ↦ h.elim (fun he ↦ he ▸ hx) And.right⟩
  exact hn (heq.symm ▸ (measurable_map hf) (orbit_borel hact (f x)))

assert_standard_axioms disproved

end TopologyByExample.OpenProblems.Resolved.AnalyticOrbitDichotomy
