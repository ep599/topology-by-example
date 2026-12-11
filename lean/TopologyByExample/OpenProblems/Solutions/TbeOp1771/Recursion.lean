/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.SquareArrays
public import TopologyByExample.Spaces.OmegaOne

/-!
# A transfinite construction of a Menger square

Every countable stage realizes a prescribed correlated pair. A finite extension can
rule out an array as a cover of the final square. In the other case we choose one entry
per row and retain their union as a constraint on all future pairs.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Topology
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples

variable {Y T F : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace T] [TopologicalSpace F] [MeasurableSpace F]
    {μ : Measure Y} {ν : Measure F} {edge : T → F → Y × Y}
    {P W : Set Y} {rels : Set (Set (Y × Y))}

/-- Finite points and one new constraint supplied by a countable stage. -/
structure SquareStage (μ : Measure Y) (ν : Measure F) (edge : T → F → Y × Y) where
  /-- The points chosen at this stage. -/
  take : Set Y
  /-- Only finitely many points are chosen at this stage. -/
  finite_take : take.Finite
  /-- The new constraint on subsequent pairs. -/
  relation : Set (Y × Y)
  /-- The new constraint satisfies the three distributional tests. -/
  large : FullPairs μ ν edge relation

/-- A certificate for one stage of the construction. -/
structure CorrectStage (A : SquareArray Y) (t : T) (P W : Set Y)
    (rels : Set (Set (Y × Y))) (s : SquareStage μ ν edge) : Prop where
  /-- The new points avoid all current marginal exclusions. -/
  allowed : s.take ⊆ W
  /-- The chosen points include an edge with the requested parameter. -/
  realizes : ∃ z, (edge t z).1 ∈ s.take ∧ (edge t z).2 ∈ s.take
  /-- The enlarged point set satisfies all earlier constraints. -/
  old : ∀ R ∈ rels, Compatible μ (P ∪ s.take) R
  /-- The enlarged point set satisfies the new constraint. -/
  fresh : Compatible μ (P ∪ s.take) s.relation
  /-- Either a row misses an actual pair or the new constraint is a selected union. -/
  decides : (∃ a ∈ P ∪ s.take, ∃ b ∈ P ∪ s.take, ∃ n, ∀ m, (a, b) ∉ A.U n m) ∨
    ∃ g, s.relation = A.selected g

variable [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure μ]
    [T2Space F] [OpensMeasurableSpace F] [IsFiniteMeasure ν] [NeZero ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop (μ.prod μ)]
    [Measure.InnerRegularCompactLTTop ν]

/-- One stage realizes its target and either witnesses row failure or retains a selected union. -/
theorem exists_correct_stage (A : SquareArray Y) (t : T) (hP : P.Countable)
    (hW : W ∈ ae μ) (hR : rels.Countable)
    (hl : ∀ R ∈ rels, FullPairs μ ν edge R) (hc : ∀ R ∈ rels, Compatible μ P R)
    (hT : Menger T) (he : Continuous (Function.uncurry edge))
    (hfst : ∀ t, Tendsto (fun z ↦ (edge t z).1) (ae ν) (ae μ))
    (hsnd : ∀ t, Tendsto (fun z ↦ (edge t z).2) (ae ν) (ae μ)) :
    ∃ s : SquareStage μ ν edge, CorrectStage A t P W rels s := by
  classical
  have hs := ae_admissible_singleton hP hW hR hl hc
  obtain ⟨z, hz⟩ := (ae_admissible_pair hs (hfst t) (hsnd t) hR
    (fun R hr ↦ (hl R hr).graph t)).exists
  let E : Set Y := {(edge t z).1, (edge t z).2}
  have hE : E.Finite := (finite_singleton _).insert _
  have h₁ : (edge t z).1 ∈ E := mem_insert _ _
  have h₂ : (edge t z).2 ∈ E := mem_insert_of_mem _ (mem_singleton _)
  by_cases hv : A.Valid μ (P ∪ E) W rels
  · obtain ⟨g, hg, hold⟩ := A.choose_valid hv (hP.union hE.countable) hW hR hl hz.2 hT he hfst hsnd
    exact ⟨⟨E, hE, A.selected g, hg⟩, hz.1, ⟨z, h₁, h₂⟩, hz.2, hold, Or.inr ⟨g, rfl⟩⟩
  · unfold SquareArray.Valid at hv
    push Not at hv
    obtain ⟨Q, hQ, hq, a, ha, b, hb, n, hn⟩ := hv
    have heq : P ∪ (E ∪ Q) = (P ∪ E) ∪ Q := union_assoc .. |>.symm
    have hg : FullPairs μ ν edge univ :=
      ⟨Eventually.of_forall (fun _ ↦ ⟨trivial, trivial⟩),
       Eventually.of_forall (fun _ ↦ ⟨trivial, trivial⟩),
       fun _ ↦ Eventually.of_forall (fun _ ↦ ⟨trivial, trivial⟩)⟩
    exact ⟨⟨E ∪ Q, hE.union hQ, univ, hg⟩, union_subset hz.1 hq.1,
      ⟨z, Or.inl h₁, Or.inl h₂⟩, heq ▸ hq.2,
      ⟨fun _ _ _ _ ↦ ⟨trivial, trivial⟩,
       fun _ _ ↦ Eventually.of_forall fun _ ↦ ⟨trivial, trivial⟩⟩,
      Or.inl ⟨a, heq.symm ▸ ha, b, heq.symm ▸ hb, n, hn⟩⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp1771

open Set Filter MeasureTheory Topology
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples

variable {Y T F : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace T] [TopologicalSpace F] [MeasurableSpace F]
    {μ : Measure Y} {ν : Measure F} {edge : T → F → Y × Y}

private def past {a : OmegaOne} (s : ∀ b, b < a → SquareStage μ ν edge) : Set Y :=
  ⋃ i : Iio a, (s i i.property).take

private def seen (base : Set (Y × Y)) {a : OmegaOne}
    (s : ∀ b, b < a → SquareStage μ ν edge) : Set (Set (Y × Y)) :=
  insert base (range (fun i : Iio a ↦ (s i i.property).relation))

omit [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace F] in
private theorem past_countable {a : OmegaOne} (s : ∀ b, b < a → SquareStage μ ν edge) :
    (past s).Countable := by
  let : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
  exact countable_iUnion fun i ↦ (s i i.property).finite_take.countable

variable [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure μ]
    [T2Space F] [OpensMeasurableSpace F] [IsFiniteMeasure ν] [NeZero ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop (μ.prod μ)]
    [Measure.InnerRegularCompactLTTop ν]

/-- Process all arrays, parametrized edges, and null exclusions through the countable ordinals. -/
theorem build_square (A : OmegaOne → SquareArray Y) (t : OmegaOne → T)
    (N : OmegaOne → Set Y) (hN : ∀ a, μ (N a) = 0)
    (base : Set (Y × Y)) (hlbase : FullPairs μ ν edge base)
    (hT : Menger T) (he : Continuous (Function.uncurry edge))
    (hfst : ∀ d, Tendsto (fun z ↦ (edge d z).1) (ae ν) (ae μ))
    (hsnd : ∀ d, Tendsto (fun z ↦ (edge d z).2) (ae ν) (ae μ)) :
    ∃ X : Set Y, (∀ a, (X ∩ N a).Countable) ∧
      (∀ a, ∃ z, (edge (t a) z).1 ∈ X ∧ (edge (t a) z).2 ∈ X) ∧
      (∀ p ∈ X, ∀ q ∈ X, (p, q) ∈ base) ∧
      ∀ a, (∀ p ∈ X, ∀ q ∈ X, ∀ n, ∃ m, (p, q) ∈ (A a).U n m) →
        ∃ g, ∀ p ∈ X, ∀ q ∈ X, (p, q) ∈ (A a).selected g := by
  classical
  let W (a : OmegaOne) : Set Y := {y | ∀ b ≤ a, y ∉ N b}
  have hw (a : OmegaOne) : W a ∈ ae μ := by
    change ∀ᵐ y ∂μ, ∀ b ∈ Iic a, y ∉ N b
    apply (ae_ball_iff ?_).mpr
    · exact fun b _ ↦ ae_iff.mpr (by simpa using hN b)
    · exact (OmegaOne.countable_Iio (Order.succ a)).mono
        (fun _ h ↦ lt_of_le_of_lt h (Order.lt_succ a))
  let step (a : OmegaOne) (s : ∀ b, b < a → SquareStage μ ν edge) : SquareStage μ ν edge := by
    let : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
    by_cases hc : ∀ R ∈ seen base s, Compatible μ (past s) R
    · have hr : (seen base s).Countable := (countable_range _).insert _
      have hl : ∀ R ∈ seen base s, FullPairs μ ν edge R := by
        rintro R (h|⟨i, rfl⟩)
        · exact h ▸ hlbase
        · exact (s i i.property).large
      exact (exists_correct_stage (A a) (t a) (past_countable s) (hw a) hr hl hc
        hT he hfst hsnd).choose
    · exact ⟨∅, finite_empty, base, hlbase⟩
  let s : OmegaOne → SquareStage μ ν edge := wellFounded_lt.fix step
  let P (a : OmegaOne) := past (a := a) (fun b _ ↦ s b)
  let H (a : OmegaOne) := seen base (a := a) (fun b _ ↦ s b)
  let G (a : OmegaOne) := CorrectStage (A a) (t a) (P a) (W a) (H a) (s a)
  have inc {i k : OmegaOne} (h : i ≤ k) : (s i).take ⊆ P k ∪ (s k).take := by
    rcases h.lt_or_eq with h|rfl
    · exact fun _ hx ↦ Or.inl (mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩)
    · exact subset_union_right
  have know {i k : OmegaOne} (h : i ≤ k) (hk : G k) :
      Compatible μ (P k ∪ (s k).take) (s i).relation := by
    rcases h.lt_or_eq with h|rfl
    · exact hk.old _ (Or.inr ⟨⟨i, h⟩, rfl⟩)
    · exact hk.fresh
  have good (a : OmegaOne) : G a := by
    refine wellFounded_lt.induction (C := G) a fun a ih ↦ ?_
    have previous (R) (hr : R ∈ H a) (b c : Iio a) :
        ∃ k : Iio a, b.val ≤ k.val ∧ c.val ≤ k.val ∧
          Compatible μ (P k ∪ (s k).take) R := by
      rcases hr with hr|⟨i, hi⟩
      · let k : Iio a := ⟨max b.val c.val,
          max_lt (show b.val < a from b.property) (show c.val < a from c.property)⟩
        exact ⟨k, le_max_left .., le_max_right ..,
          (ih k k.property).old R (Or.inl hr)⟩
      · let k : Iio a := ⟨max i.val (max b.val c.val),
          max_lt (show i.val < a from i.property)
            (max_lt (show b.val < a from b.property) (show c.val < a from c.property))⟩
        exact ⟨k, (le_max_left ..).trans (le_max_right ..),
          (le_max_right ..).trans (le_max_right ..),
          hi ▸ know (le_max_left ..) (ih k k.property)⟩
    have hc : ∀ R ∈ H a, Compatible μ (P a) R := by
      intro R hr
      constructor
      · intro x hx y hy
        obtain ⟨b, hb⟩ := mem_iUnion.mp hx
        obtain ⟨c, hc⟩ := mem_iUnion.mp hy
        obtain ⟨k, hbk, hck, hk⟩ := previous R hr b c
        exact hk.pair_mem x (inc hbk hb) y (inc hck hc)
      · intro x hx
        obtain ⟨b, hb⟩ := mem_iUnion.mp hx
        obtain ⟨k, hbk, _, hk⟩ := previous R hr b b
        exact hk.full x (inc hbk hb)
    have heq : s a = step a (fun b _ ↦ s b) := wellFounded_lt.fix_eq _ _
    change CorrectStage _ _ _ _ _ _
    rw [heq]
    dsimp only [step]
    rw [dite_eq_left hc]
    exact Classical.choose_spec _
  let X := ⋃ a, (s a).take
  have htake (a : OmegaOne) : (s a).take ⊆ X := subset_iUnion (fun b ↦ (s b).take) a
  have hp (a : OmegaOne) : P a ∪ (s a).take ⊆ X :=
    union_subset (iUnion_subset (fun i : Iio a ↦ htake i)) (htake a)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro a
    apply (past_countable (a := a) (fun b _ ↦ s b)).mono
    rintro y ⟨hy, hyN⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    rcases lt_or_ge b a with h|h
    · exact mem_iUnion.mpr ⟨⟨b, h⟩, hb⟩
    · exact False.elim ((good b).allowed hb a h hyN)
  · intro a
    obtain ⟨z, hl, hr⟩ := (good a).realizes
    exact ⟨z, htake a hl, htake a hr⟩
  · intro x hx y hy
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hy
    let k := max b c
    exact (((good k).old base (Or.inl rfl)).pair_mem x (inc (le_max_left ..) hb)
      y (inc (le_max_right ..) hc)).1
  · intro a hcover
    have nogap : ¬ ∃ x ∈ P a ∪ (s a).take, ∃ y ∈ P a ∪ (s a).take,
        ∃ n, ∀ m, (x, y) ∉ (A a).U n m := by
      rintro ⟨x, hx, y, hy, n, hn⟩
      obtain ⟨m, hm⟩ := hcover x (hp a hx) y (hp a hy) n
      exact hn m hm
    obtain ⟨g, hg⟩ := (good a).decides.resolve_left nogap
    refine ⟨g, fun x hx y hy ↦ ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hy
    let k := max a (max b c)
    rw [← hg]
    exact ((know (le_max_left ..) (good k)).pair_mem x
      (inc ((le_max_left ..).trans (le_max_right ..)) hb) y
      (inc ((le_max_right ..).trans (le_max_right ..)) hc)).1

end TopologyByExample.OpenProblems.Solutions.TbeOp1771
