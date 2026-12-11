/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Fibers
public import TopologyByExample.OpenProblems.Solutions.TbeOp1771.Admissibility

/-!
# Choosing from open covers of the square

If every admissible finite extension is covered in each row, five requirements on the
selected union can be met on separate blocks of rows. They account for independent
draws, repeated points, correlated draws, pairs with an old point, and old pairs.

This file was written by Codex (OpenAI’s GPT-6) under the direction of Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Topology
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples

variable {Y : Type*} [TopologicalSpace Y]

/-- Increasing rows of open subsets of a square. -/
structure SquareArray (Y : Type*) [TopologicalSpace Y] where
  /-- The open entries, indexed first by row, then by column. -/
  U : ℕ → ℕ → Set (Y × Y)
  /-- Every entry is open. -/
  op : ∀ n m, IsOpen (U n m)
  /-- Each row increases with the column index. -/
  mono : ∀ n, Monotone (U n)

namespace SquareArray
variable (A : SquareArray Y)

/-- The union of the chosen entries, one per row. -/
def selected (g : ℕ → ℕ) : Set (Y × Y) := ⋃ n, A.U n (g n)

/-- Each selected pair and its reverse fit into one term of a row when both are covered. -/
theorem both_of_cover (n : ℕ) (a b : Y) (h : ∃ m, (a, b) ∈ A.U n m)
    (h' : ∃ m, (b, a) ∈ A.U n m) : ∃ m, Both (A.U n m) a b := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨max i j, A.mono n (le_max_left _ _) hi, A.mono n (le_max_right _ _) hj⟩

/-- Draws parameterized by a Menger space can be selected in all parameter fibers at once. -/
theorem select_map {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] [T2Space F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    (μ : Measure F) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (hB : Menger B) (f : B × F → Y × Y) (hf : Continuous f) (r : ℕ → ℕ)
    (h : ∀ n b, ∀ᵐ z ∂μ, ∃ m, Both (A.U (r n) m) (f (b, z)).1 (f (b, z)).2) :
    ∃ g : ℕ → ℕ, ∀ b, ∀ᵐ z ∂μ,
      Both (⋃ n, A.U (r n) (g n)) (f (b, z)).1 (f (b, z)).2 := by
  let V (n m : ℕ) := (f ⁻¹' A.U (r n) m) ∩ ((Prod.swap ∘ f) ⁻¹' A.U (r n) m)
  have ho (n m) : IsOpen (V n m) :=
    ((A.op _ _).preimage hf).inter ((A.op _ _).preimage (continuous_swap.comp hf))
  have hm (n) : Monotone (V n) := fun _ _ hij ↦
    inter_subset_inter (preimage_mono (A.mono _ hij)) (preimage_mono (A.mono _ hij))
  obtain ⟨g, hg⟩ := menger_fiber_selection μ hB V ho hm h
  refine ⟨g, fun b ↦ ?_⟩
  filter_upwards [hg b] with z hz
  obtain ⟨n, h1, h2⟩ := hz
  exact ⟨mem_iUnion.mpr ⟨n, h1⟩, mem_iUnion.mpr ⟨n, h2⟩⟩

/-- Countably many monotone requirements on a selected union can use disjoint blocks of rows. -/
theorem select_many {ι : Type*} [Countable ι] (req : ι → Set (Y × Y) → Prop)
    (mono : ∀ i {S T}, S ⊆ T → req i S → req i T)
    (h : ∀ i (r : ℕ → ℕ), ∃ g : ℕ → ℕ, req i (⋃ n, A.U (r n) (g n))) :
    ∃ g : ℕ → ℕ, ∀ i, req i (A.selected g) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨fun _ ↦ 0, isEmptyElim⟩
  | inr hi =>
    let := hi
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    choose g hg using fun k ↦ h (e k) (Nat.pair k)
    let f (n : ℕ) := g n.unpair.1 n.unpair.2
    refine ⟨f, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := he i
    apply mono _ ?_ (hg k)
    apply iUnion_subset
    intro n p hp
    exact mem_iUnion.mpr ⟨Nat.pair k n, by simpa [f] using hp⟩

end SquareArray
end TopologyByExample.OpenProblems.Solutions.TbeOp1771

open Set Filter MeasureTheory Topology
namespace TopologyByExample.OpenProblems.Solutions.TbeOp1771

open SelectionPrinciples

variable {Y T F : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace T] [TopologicalSpace F] [MeasurableSpace F]
    {μ : Measure Y} {ν : Measure F} {edge : T → F → Y × Y}
    {P W : Set Y} {rels : Set (Set (Y × Y))}

namespace SquareArray

/-- Every finite extension that is still possible is covered, including pairs with older points. -/
def Valid (A : SquareArray Y) (μ : Measure Y) (P W : Set Y)
    (rels : Set (Set (Y × Y))) : Prop :=
  ∀ Q : Set Y, Q.Finite → Admissible μ P W Q rels →
    ∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, ∀ n, ∃ m, (a, b) ∈ A.U n m

/-- An admissible pair and its reversal occur together in some entry of each increasing row. -/
theorem Valid.both {A : SquareArray Y} (v : A.Valid μ P W rels)
    {Q : Set Y} (hf : Q.Finite) (hq : Admissible μ P W Q rels)
    {a b : Y} (ha : a ∈ P ∪ Q) (hb : b ∈ P ∪ Q) (n : ℕ) :
    ∃ m, Both (A.U n m) a b :=
  A.both_of_cover n a b (v Q hf hq a ha b hb n) (v Q hf hq b hb a ha n)

/-- The five requirements to preserve upon retaining a selected union. -/
inductive Test where
  | independent | diagonal | graph | mixed | pinned
  deriving DecidableEq, Fintype

/-- The property of a relation required by one of the five tests. -/
def Test.holds (μ : Measure Y) (ν : Measure F) (edge : T → F → Y × Y) (P : Set Y)
    (i : Test) (R : Set (Y × Y)) : Prop :=
  match i with
  | .independent => ∀ᵐ z ∂μ.prod μ, Both R z.1 z.2
  | .diagonal => ∀ᵐ z ∂μ, Both R z z
  | .graph => ∀ t, ∀ᵐ z ∂ν, Both R (edge t z).1 (edge t z).2
  | .mixed => ∀ p ∈ P, FullAt μ R p
  | .pinned => ∀ a ∈ P, ∀ b ∈ P, Both R a b

omit [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace F] in
/-- Enlarging a relation preserves every test. -/
theorem Test.holds_mono (i : Test) {A B : Set (Y × Y)} (h : A ⊆ B)
    (hs : i.holds μ ν edge P A) : i.holds μ ν edge P B := by
  have mono {a b : Y} (h1 : Both A a b) : Both B a b := ⟨h h1.1, h h1.2⟩
  cases i with
  | independent => exact hs.mono fun _ ↦ mono
  | diagonal => exact hs.mono fun _ ↦ mono
  | graph => exact fun t ↦ (hs t).mono fun _ ↦ mono
  | mixed => exact fun p hp ↦ (hs p hp).mono fun _ ↦ mono
  | pinned => exact fun a ha b hb ↦ mono (hs a ha b hb)

variable [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure μ]
    [T2Space F] [OpensMeasurableSpace F] [IsFiniteMeasure ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop (μ.prod μ)]
    [Measure.InnerRegularCompactLTTop ν]

/-- One choice from each row meets all five tests for a valid array. -/
theorem choose_valid (A : SquareArray Y) (v : A.Valid μ P W rels)
    (hP : P.Countable) (hW : W ∈ ae μ) (hR : rels.Countable)
    (hl : ∀ R ∈ rels, FullPairs μ ν edge R) (hc : ∀ R ∈ rels, Compatible μ P R)
    (hT : Menger T) (he : Continuous (Function.uncurry edge))
    (hfst : ∀ t, Tendsto (fun z ↦ (edge t z).1) (ae ν) (ae μ))
    (hsnd : ∀ t, Tendsto (fun z ↦ (edge t z).2) (ae ν) (ae μ)) :
    ∃ g, FullPairs μ ν edge (A.selected g) ∧ Compatible μ P (A.selected g) := by
  classical
  let : Countable P := hP.to_subtype
  have hs := ae_admissible_singleton hP hW hR hl hc
  have h2 {a b : Y} (h : Admissible μ P W {a, b} rels) (n : ℕ) :
      ∃ m, Both (A.U n m) a b :=
    v.both ((finite_singleton _).insert _) h
      (Or.inr (mem_insert _ _)) (Or.inr (mem_insert_of_mem _ (mem_singleton _))) n
  have h1 {a : Y} (h : Admissible μ P W {a} rels) (n : ℕ) :
      ∃ m, Both (A.U n m) a a :=
    v.both (finite_singleton _) h (Or.inr (mem_singleton _)) (Or.inr (mem_singleton _)) n
  have hempty : Admissible μ P W ∅ rels := ⟨empty_subset _, by simpa using hc⟩
  have step (i : Test) (r : ℕ → ℕ) :
      ∃ g : ℕ → ℕ, i.holds μ ν edge P (⋃ n, A.U (r n) (g n)) := by
    cases i with
    | independent =>
      have hpair := ae_admissible_pair hs Measure.quasiMeasurePreserving_fst.tendsto_ae
        Measure.quasiMeasurePreserving_snd.tendsto_ae hR (fun R hr ↦ (hl R hr).independent)
      obtain ⟨g, hg⟩ := A.select_map (μ.prod μ) (menger_of_countable (X := Unit))
        (fun z : Unit × (Y × Y) ↦ z.2) continuous_snd r (fun n _ ↦
          hpair.mono fun _ hy ↦ h2 hy (r n))
      exact ⟨g, hg ()⟩
    | diagonal =>
      obtain ⟨g, hg⟩ := A.select_map μ (menger_of_countable (X := Unit))
        (fun z : Unit × Y ↦ (z.2, z.2)) (continuous_snd.prodMk continuous_snd) r
        (fun n _ ↦ hs.mono fun _ hy ↦ h1 hy (r n))
      exact ⟨g, hg ()⟩
    | graph =>
      apply A.select_map ν hT (Function.uncurry edge) he r
      intro n t
      have ht := ae_admissible_pair hs (hfst t) (hsnd t) hR (fun R hr ↦ (hl R hr).graph t)
      exact ht.mono fun _ hy ↦ h2 hy (r n)
    | mixed =>
      obtain ⟨g, hg⟩ := A.select_map μ (menger_of_countable (X := P))
        (fun z : P × Y ↦ (z.1.val, z.2))
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) r
        (fun n p ↦ hs.mono fun z hz ↦
          v.both (finite_singleton z) hz (Or.inl p.property) (Or.inr (mem_singleton z)) (r n))
      exact ⟨g, fun p hp ↦ hg ⟨p, hp⟩⟩
    | pinned =>
      let f (p : P × P) : Y × Y := (p.1.val, p.2.val)
      have hf : Continuous f :=
        (continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)
      let V (n m : ℕ) := (f ⁻¹' A.U (r n) m) ∩ ((Prod.swap ∘ f) ⁻¹' A.U (r n) m)
      obtain ⟨g, hg⟩ := menger_array (menger_of_countable (X := P × P)) V
        (fun n m ↦ ((A.op _ _).preimage hf).inter ((A.op _ _).preimage (continuous_swap.comp hf)))
        (fun n _ _ hij ↦ inter_subset_inter (preimage_mono (A.mono _ hij))
          (preimage_mono (A.mono _ hij)))
        (fun n p ↦ v.both finite_empty hempty (Or.inl p.1.property) (Or.inl p.2.property) (r n))
      refine ⟨g, fun a ha b hb ↦ ?_⟩
      obtain ⟨n, h1, h2⟩ := hg (⟨a, ha⟩, ⟨b, hb⟩)
      exact ⟨mem_iUnion.mpr ⟨n, h1⟩, mem_iUnion.mpr ⟨n, h2⟩⟩
  obtain ⟨g, hg⟩ := A.select_many (fun i ↦ Test.holds μ ν edge P i)
    (fun i _ _ h ↦ i.holds_mono h) step
  exact ⟨g, ⟨hg .independent, hg .diagonal, hg .graph⟩, ⟨hg .pinned, hg .mixed⟩⟩

end SquareArray
end TopologyByExample.OpenProblems.Solutions.TbeOp1771
