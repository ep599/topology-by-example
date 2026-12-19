/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.UrysohnsLemma
public import TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces
public import TopologyByExample.OpenProblems.RecentProgress3Part2
public import TopologyByExample.OpenProblems.SelectionAndReals

/-!
# Scheepers's conjecture and diagonal selection at zero

We relate TBE-OP-0813 to TBE-OP-0577 via the Fremlin–Scheepers characterization of wQN
and Scheepers's implication from the open cover selection principle. See Theorem 1 and
the discussion after Theorem 2 of L. Bukovský and J. Šupina, *Modifications of sequence
selection principles*, Topology Appl. 160 (2013), 2356–2370.

For the passage from families to sequences we delete a growing finite block from each
row. Thus no fixed exceptional value can occur infinitely often on a selected diagonal.
For the wQN characterization a finite maximum, truncated at a height depending on the
row, encodes the first several values of a column in a single continuous function.

To compare with TBE-OP-0818, we show that each wQN subset of the real line has a
translate in the irrationals. A diagonal through countably many rows of bumps on disjoint open
sets supplies a dense Gδ in its complement.

For TBE-OP-0812, the clopen selection characterization of Sakai and Bukovský–Haleš
is combined with a reduction to a real image. Encode the countably many clopens
needed to describe the chosen covers by a map into Cantor space. In the converse
direction the meagreness argument supplies clopen refinements of cozero covers.

This file was written by Codex (OpenAI's GPT-6 model) working under the direction of
Evgenii Pavlov.
-/

open Set Filter Function Topology
open TopologyByExample.SelectionPrinciples
open TopologyByExample.OpenProblems.RecentProgress3Part2

namespace TopologyByExample.OpenProblems.Resolved.ScheepersWqn

variable {α β : Type}

private def Family (y : α) (p : β → α → Prop) (A : Set α) : Prop :=
  A.Countable ∧ A.Infinite ∧ y ∉ A ∧ ∀ b, {a ∈ A | ¬ p b a}.Finite

private theorem family_range {y : α} {p : β → α → Prop}
    (sep : ∀ a, a ≠ y → ∃ b, ¬ p b a) {f : ℕ → α} (hne : ∀ n, f n ≠ y)
    (hf : ∀ b, ∀ᶠ n in atTop, p b (f n)) : Family y p (range f) := by
  have miss : ∀ b, {a ∈ range f | ¬ p b a}.Finite := by
    intro b
    have h := hf b
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
    refine (h.image f).subset ?_
    rintro a ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, hn, rfl⟩
  refine ⟨countable_range _, ?_, fun ⟨n, h⟩ => hne n h, miss⟩
  intro hfin
  have avoid : ∀ᶠ n in atTop, ∀ a ∈ range f, f n ≠ a := by
    rw [eventually_all_finite hfin]
    rintro _ ⟨m, rfl⟩
    obtain ⟨b, hb⟩ := sep _ (hne m)
    filter_upwards [hf b] with n hn h
    exact hb (h ▸ hn)
  obtain ⟨n, hn⟩ := avoid.exists
  exact hn _ (mem_range_self n) rfl

private theorem select_sequence (y : α) (p : β → α → Prop)
    (hy : ∀ b, p b y) (sep : ∀ a, a ≠ y → ∃ b, ¬ p b a)
    (f : ℕ → ℕ → α) (hf : ∀ n b, ∀ᶠ m in atTop, p b (f n m))
    (sel : ∀ A : ℕ → Set α, (∀ n, Family y p (A n)) →
      (∀ n, A n ⊆ ⋃ i, range (f i)) →
      ∃ a : ℕ → α, (∀ n, a n ∈ A n) ∧ ∀ b, {z ∈ range a | ¬ p b z}.Finite) :
    ∃ k : ℕ → ℕ, ∀ b, ∀ᶠ n in atTop, p b (f n (k n)) := by
  classical
  by_cases hall : ∀ n, y ∈ range (f n)
  · choose k hk using hall
    exact ⟨k, fun b => Eventually.of_forall fun n => (hk n).symm ▸ hy b⟩
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  let i (n : ℕ) := if y ∈ range (f n) then r else n
  have hi (n : ℕ) : y ∉ range (f (i n)) := by
    unfold i
    split <;> assumption
  let D (n : ℕ) := (fun z : ℕ × ℕ => f z.1 z.2) '' (Iic n ×ˢ Iic n)
  let A (n : ℕ) := range (f (i n)) \ D n
  have hA (n : ℕ) : Family y p (A n) := by
    have h := family_range sep (f := f (i n)) (fun m e => hi n ⟨m, e⟩) (hf (i n))
    refine ⟨h.1.mono sdiff_subset,
      h.2.1.sdiff (((finite_Iic n).prod (finite_Iic n)).image _),
      fun hy' => hi n hy'.1, fun b => (h.2.2.2 b).subset ?_⟩
    exact fun a ha => ⟨ha.1.1, ha.2⟩
  obtain ⟨a, ha, hp⟩ := sel A hA fun n z hz => mem_iUnion.mpr ⟨i n, hz.1⟩
  have hx (n : ℕ) : ∃ m, f n m = y ∨ f n m = a n := by
    by_cases h : y ∈ range (f n)
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, Or.inl hm⟩
    · have ha' := (ha n).1
      rw [show i n = n from ite_eq_right h] at ha'
      obtain ⟨m, hm⟩ := ha'
      exact ⟨m, Or.inr hm⟩
  choose k hk using hx
  refine ⟨k, fun b => ?_⟩
  have avoid : ∀ᶠ n in atTop, ∀ z ∈ {z ∈ range a | ¬ p b z}, a n ≠ z := by
    rw [eventually_all_finite (hp b)]
    rintro z ⟨⟨m, rfl⟩, -⟩
    obtain ⟨j, hj⟩ := (ha m).1
    filter_upwards [eventually_ge_atTop (i m), eventually_ge_atTop j] with n hn hn' e
    exact (ha n).2 ⟨(i m, j), ⟨hn, hn'⟩, hj.trans e.symm⟩
  filter_upwards [avoid] with n hn
  rcases hk n with e | e
  · exact e.symm ▸ hy b
  · rw [e]
    exact by_contra fun h => hn _ ⟨mem_range_self n, h⟩ rfl

private def NullFamily {Y : Type} [TopologicalSpace Y] (y : Y) (A : Set Y) : Prop :=
  A.Countable ∧ A.Infinite ∧ y ∉ A ∧ ∀ U, IsOpen U → y ∈ U → (A \ U).Finite

private def NullSelection {Y : Type} [TopologicalSpace Y] (y : Y) : Prop :=
  ∀ A : ℕ → Set Y, (∀ n, NullFamily y (A n)) →
    ∃ f : ℕ → Y, (∀ n, f n ∈ A n) ∧ NullFamily y (range f)

private theorem null_iff {Y : Type} [TopologicalSpace Y] [T1Space Y] (y : Y) :
    NullSelection y ↔ ∀ f : ℕ → ℕ → Y, (∀ n, Tendsto (f n) atTop (𝓝 y)) →
      ∃ k : ℕ → ℕ, Tendsto (fun n => f n (k n)) atTop (𝓝 y) := by
  let B := {U : Set Y // IsOpen U ∧ y ∈ U}
  let p : B → Y → Prop := fun b z => z ∈ b.val
  have sep : ∀ z, z ≠ y → ∃ b, ¬ p b z := fun z h =>
    ⟨⟨{z}ᶜ, isClosed_singleton.isOpen_compl, Ne.symm h⟩, fun e => e rfl⟩
  have conv (f : ℕ → Y) : Tendsto f atTop (𝓝 y) ↔ ∀ b, ∀ᶠ n in atTop, p b (f n) :=
    ⟨fun h b => h.eventually (b.property.1.eventually_mem b.property.2),
      fun h => tendsto_nhds.mpr fun U hU hy => h ⟨U, hU, hy⟩⟩
  have toNull {A : Set Y} (h : Family y p A) : NullFamily y A :=
    ⟨h.1, h.2.1, h.2.2.1, fun U hU hy => h.2.2.2 ⟨U, hU, hy⟩⟩
  constructor
  · intro h f hf
    refine (select_sequence y p (fun b => b.property.2) sep f
      (fun n => (conv _).mp (hf n)) ?_).imp fun k hk => (conv _).mpr hk
    intro A hA _
    obtain ⟨a, ha, hm⟩ := h A fun n => toNull (hA n)
    exact ⟨a, ha, fun b => hm.2.2.2 _ b.property.1 b.property.2⟩
  · intro h A hA
    let f (n m : ℕ) : Y := ((hA n).2.1.natEmbedding _ m).val
    have hmem (n m : ℕ) : f n m ∈ A n := ((hA n).2.1.natEmbedding _ m).property
    have hf (n : ℕ) : Tendsto (f n) atTop (𝓝 y) := by
      refine (conv _).mpr fun b => ?_
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
      have hi : Injective (f n) :=
        Subtype.val_injective.comp ((hA n).2.1.natEmbedding _).injective
      exact (((hA n).2.2.2 _ b.property.1 b.property.2).preimage hi.injOn).subset
        fun m hm => ⟨hmem n m, hm⟩
    obtain ⟨k, hk⟩ := h f hf
    exact ⟨_, fun n => hmem n (k n), toNull (family_range sep
      (fun n eq => (hA n).2.2.1 (eq ▸ hmem n (k n))) ((conv _).mp hk))⟩

variable {X : Type} [TopologicalSpace X]

private theorem sequence_of_subfamily (P : Set X → Prop)
    (h : SelectionS1 {A ∈ gammaCovers X | ∀ s ∈ A, P s} (gammaCovers X))
    (U : ℕ → ℕ → Set X) (ho : ∀ n m, IsOpen (U n m) ∧ P (U n m))
    (hu : ∀ n x, ∀ᶠ m in atTop, x ∈ U n m) :
    ∃ k : ℕ → ℕ, ∀ x, ∀ᶠ n in atTop, x ∈ U n (k n) := by
  have sep (s : Set X) (hs : s ≠ univ) : ∃ x, x ∉ s := not_forall.mp (mt eq_univ_of_forall hs)
  apply select_sequence univ (fun (x : X) s => x ∈ s) mem_univ sep U hu
  intro A hA hsub
  have hgood (n : ℕ) (s : Set X) (hs : s ∈ A n) : IsOpen s ∧ P s := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub n hs)
    obtain ⟨j, rfl⟩ := hi
    exact ho i j
  have hg (n : ℕ) : A n ∈ gammaCovers X ∧ ∀ s ∈ A n, P s := by
    have hc : IsCover (A n) := by
      refine ⟨(hA n).2.1.nonempty, fun x => ?_, (hA n).2.2.1⟩
      obtain ⟨s, hs, hs'⟩ := ((hA n).2.1.sdiff ((hA n).2.2.2 x)).nonempty
      exact ⟨s, hs, by_contra fun hn => hs' ⟨hs, hn⟩⟩
    exact ⟨⟨⟨hc, fun s hs => (hgood n s hs).1⟩, hc, (hA n).2.1, (hA n).2.2.2⟩,
      fun s hs => (hgood n s hs).2⟩
  obtain ⟨a, ha, hg'⟩ := h A hg
  exact ⟨a, ha, hg'.2.finite_missing⟩

private theorem gamma_sequence (h : SelectionS1 (gammaCovers X) (gammaCovers X))
    (U : ℕ → ℕ → Set X) (ho : ∀ n m, IsOpen (U n m))
    (hu : ∀ n x, ∀ᶠ m in atTop, x ∈ U n m) :
    ∃ k : ℕ → ℕ, ∀ x, ∀ᶠ n in atTop, x ∈ U n (k n) :=
  sequence_of_subfamily (fun _ => True) (fun A hA => h A fun n => (hA n).1)
    U (fun n m => ⟨ho n m, trivial⟩) hu

private def zeroFn (X : Type) [TopologicalSpace X] : CpSpace X :=
  ⟨fun _ => 0, continuous_const⟩

private def Diagonal (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : ℕ → ℕ → CpSpace X, (∀ n, Tendsto (f n) atTop (𝓝 (zeroFn X))) →
    ∃ k : ℕ → ℕ, Tendsto (fun n => f n (k n)) atTop (𝓝 (zeroFn X))

private theorem pointwise (f : ℕ → CpSpace X) :
    Tendsto f atTop (𝓝 (zeroFn X)) ↔
      ∀ x : X, Tendsto (fun n => (f n).val x) atTop (𝓝 0) := by
  have h : Tendsto f atTop (𝓝 (zeroFn X)) ↔
      Tendsto (fun n => (f n).val) atTop (𝓝 (zeroFn X).val) :=
    tendsto_subtype_rng (p := fun g : X → ℝ => Continuous g)
  rw [h, tendsto_pi_nhds]
  rfl

private noncomputable def height (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

private theorem height_lim : Tendsto height atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem abs_lt_iff_tendsto {f : ℕ → ℝ} :
    Tendsto f atTop (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero]

private theorem diagonal_of_gamma (h : SelectionS1 (gammaCovers X) (gammaCovers X)) :
    Diagonal X := by
  intro f hf
  let U (n m : ℕ) := {x : X | |(f n m).val x| < height n}
  have ho (n m : ℕ) : IsOpen (U n m) :=
    isOpen_lt (f n m).property.abs continuous_const
  obtain ⟨k, hk⟩ := gamma_sequence h U ho fun n x =>
    abs_lt_iff_tendsto.mp ((pointwise _).mp (hf n) x) _ (height_pos n)
  refine ⟨k, (pointwise _).mpr fun x => abs_lt_iff_tendsto.mpr fun ε hε => ?_⟩
  filter_upwards [hk x, height_lim.eventually (gt_mem_nhds hε)] with n hn hn'
  exact lt_trans hn hn'

private theorem wqn_of_diagonal (h : Diagonal X) : IsWqnSpace X := by
  intro f hf
  let g (n m : ℕ) : CpSpace X :=
    ⟨fun x => f (n + m) x / height n, (f _).continuous.div_const _⟩
  have hg (n : ℕ) : Tendsto (g n) atTop (𝓝 (zeroFn X)) := by
    refine (pointwise _).mpr fun x => ?_
    have hnm : Tendsto (fun m : ℕ => n + m) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
    have hv := ((hf x).comp hnm).div_const (height n)
    rw [zero_div] at hv
    exact hv
  obtain ⟨k, hk⟩ := h g hg
  obtain ⟨φ, hφ, hu⟩ := strictMono_subseq_of_id_le (u := fun n => n + k n)
    fun _ => Nat.le_add_right _ _
  refine ⟨_, height ∘ φ, hu, fun n => height_pos _, height_lim.comp hφ.tendsto_atTop, fun x => ?_⟩
  have hx := (abs_lt_iff_tendsto.mp ((pointwise _).mp hk x) 1 one_pos)
  have he : ∀ᶠ n in atTop, |f (φ n + k (φ n)) x| < height (φ n) := by
    filter_upwards [hφ.tendsto_atTop.eventually hx] with n hn
    change |f (φ n + k (φ n)) x / height (φ n)| < 1 at hn
    rw [abs_div, abs_of_pos (height_pos _), div_lt_iff₀ (height_pos _), one_mul] at hn
    exact hn
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at he
  exact he.subset fun n hn => not_lt.mpr hn

private theorem diagonal_of_wqn (h : IsWqnSpace X) : Diagonal X := by
  intro f hf
  let F (m i : ℕ) (x : X) := min (height i) |(f i m).val x|
  let G (m : ℕ) : C(X, ℝ) :=
    ⟨fun x => (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun i => F m i x),
     Continuous.finset_sup'_apply (f := F m) _ fun i _ =>
       continuous_const.min (f i m).property.abs⟩
  have hle (m i : ℕ) (hi : i ≤ m) (x : X) : F m i x ≤ G m x :=
    Finset.le_sup' (fun i => F m i x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hg (x : X) : Tendsto (fun m => G m x) atTop (𝓝 0) := by
    refine abs_lt_iff_tendsto.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (height_lim.eventually (gt_mem_nhds hε))
    have hsmall : ∀ᶠ m in atTop, ∀ i ∈ Finset.range N, |(f i m).val x| < ε :=
      (eventually_all_finset _).mpr fun i _ =>
        abs_lt_iff_tendsto.mp ((pointwise _).mp (hf i) x) ε hε
    filter_upwards [hsmall] with m hm
    have hnonneg : 0 ≤ G m x :=
      (le_min (height_pos 0).le (abs_nonneg _)).trans (hle m 0 (Nat.zero_le m) x)
    rw [abs_of_nonneg hnonneg]
    refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun i _ => ?_
    rcases lt_or_ge i N with hi | hi
    · exact lt_of_le_of_lt (min_le_right _ _) (hm i (Finset.mem_range.mpr hi))
    · exact lt_of_le_of_lt (min_le_left _ _) (hN i hi)
  obtain ⟨k, ε, hk, -, hε, hx⟩ := h G hg
  have hchoice (n : ℕ) : ∃ j, n ≤ j ∧ ε j < height n :=
    ((eventually_ge_atTop n).and (hε.eventually (gt_mem_nhds (height_pos n)))).exists
  choose j hj hj' using hchoice
  have hjlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  refine ⟨fun n => k (j n), (pointwise _).mpr fun x => abs_lt_iff_tendsto.mpr fun δ hδ => ?_⟩
  have hgood : ∀ᶠ i in atTop, |G (k i) x| < ε i := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact (hx x).subset fun i hi => not_lt.mp hi
  filter_upwards [hjlim.eventually hgood, height_lim.eventually (gt_mem_nhds hδ)] with n hn hδ'
  have hbound : F (k (j n)) n x < height n :=
    (hle _ _ ((hj n).trans (hk.id_le _)) x).trans_lt
      ((le_abs_self _).trans_lt (hn.trans (hj' n)))
  exact ((min_lt_iff.mp hbound).resolve_left (lt_irrefl _)).trans hδ'

private theorem null_iff_wqn : NullSelection (zeroFn X) ↔ IsWqnSpace X := by
  have : T1Space (CpSpace X) := by
    change T1Space {f : X → ℝ // Continuous f}
    infer_instance
  exact (null_iff (zeroFn X)).trans ⟨wqn_of_diagonal, diagonal_of_wqn⟩

/-- The wQN formulation on the real line is equivalent to the selection problem in
the pointwise function space, with convergence of families of distinct functions. -/
public theorem wqn_iff_selection :
    ScheepersConjectureRealsWqnImpliesS1GammaGamma ↔
      SelectionAndReals.S1Gamma0Gamma0CpEquivS1GammaGamma := by
  constructor
  · intro h X
    exact ⟨fun hX => h X (null_iff_wqn.mp hX),
      fun hX => null_iff_wqn.mpr (wqn_of_diagonal (diagonal_of_gamma hX))⟩
  · intro h X hX
    exact (h X).mp (null_iff_wqn.mpr hX)


private theorem bumps {V : Set ℝ} (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ f : ℕ → C(ℝ, ℝ), (∀ x, Tendsto (fun m => f m x) atTop (𝓝 0)) ∧
      ∀ m, ∃ x ∈ V, f m x = 1 := by
  obtain ⟨v, hv⟩ := hne
  have : Infinite V := (infinite_of_mem_nhds v (ho.mem_nhds hv)).to_subtype
  obtain ⟨U, hi, hu, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint V
  let W (m : ℕ) := Subtype.val '' U m
  have hw (m : ℕ) : IsOpen (W m) := ho.isOpenMap_subtypeVal _ (hu m)
  choose x hx using fun m => (hi m).nonempty
  have hxw (m : ℕ) : (x m).val ∈ W m := mem_image_of_mem _ (hx m)
  choose f hzero hone _ using fun m => exists_continuous_zero_one_of_isClosed
    (hw m).isClosed_compl (isClosed_singleton (x := (x m).val))
      (disjoint_singleton_right.mpr fun h => h (hxw m))
  refine ⟨f, fun y => ?_, fun m => ⟨_, (x m).property, hone m (mem_singleton _)⟩⟩
  have hfin : {m | y ∈ W m}.Finite := by
    apply Subsingleton.finite
    intro i hi' j hj'
    exact hd.eq (not_disjoint_iff.mpr (by
      obtain ⟨a, ha, rfl⟩ := hi'
      obtain ⟨b, hb, e⟩ := hj'
      exact ⟨a, ha, Subtype.val_injective e ▸ hb⟩))
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, ← Nat.cofinite_eq_atTop, eventually_cofinite]
  exact hfin.subset fun m hm => by_contra fun hy => hm (hzero m hy).symm

open TopologicalSpace in
private theorem dense_opens {S : Set ℝ} (h : Diagonal S) :
    ∃ D : ℕ → Set ℝ, (∀ i, IsOpen (D i)) ∧ (∀ i, Dense (D i)) ∧ Disjoint S (⋂ i, D i) := by
  obtain ⟨B, hc, he, hb⟩ := exists_countable_basis ℝ
  obtain ⟨V, hV, -⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
  obtain ⟨b, rfl⟩ := hc.exists_eq_range ⟨V, hV⟩
  let W (n : ℕ) := b (Nat.unpair n).1
  have hw (n : ℕ) : W n ∈ range b := mem_range_self _
  choose f hf hx using fun n =>
    bumps (hb.isOpen (hw n)) (ne_empty_iff_nonempty.mp fun e => he (e ▸ hw n))
  let g (n m : ℕ) : CpSpace S :=
    ⟨fun x => f n m x.val, (f n m).continuous.comp continuous_subtypeVal⟩
  obtain ⟨k, hk⟩ := h g fun n => (pointwise _).mpr fun x => hf n x.val
  let D (i : ℕ) := ⋃ n ≥ i, {x : ℝ | 1 / 2 < f n (k n) x}
  refine ⟨D, fun i => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (f n (k n)).continuous, fun i => ?_, disjoint_left.mpr ?_⟩
  · refine hb.dense_iff.mpr ?_
    rintro _ ⟨j, rfl⟩ _
    obtain ⟨x, hxw, hxe⟩ := hx (Nat.pair j i) (k (Nat.pair j i))
    have hxb : x ∈ b j := by simpa [W] using hxw
    have hxd : x ∈ D i := mem_iUnion₂.mpr
      ⟨Nat.pair j i, Nat.right_le_pair j i, show 1 / 2 < f _ _ x by rw [hxe]; norm_num⟩
    exact ⟨x, hxb, hxd⟩
  · intro x hxs hd
    have ht := (pointwise _).mp hk ⟨x, hxs⟩
    obtain ⟨i, hi⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by
      norm_num)))
    obtain ⟨n, hn, hx'⟩ := mem_iUnion₂.mp (mem_iInter.mp hd i)
    exact (hi n hn).not_ge hx'.le

private abbrev Irr := {x : ℝ // ∀ q : ℚ, x ≠ (q : ℝ)}

private theorem into_irrationals {S : Set ℝ} (h : Diagonal S) :
    ∃ e : S → Irr, IsEmbedding e := by
  obtain ⟨D, ho, hd, hS⟩ := dense_opens h
  let U (p : ℕ × ℚ) := Homeomorph.addRight (p.2 : ℝ) ⁻¹' D p.1
  have hu (p : ℕ × ℚ) : IsOpen (U p) :=
    (ho p.1).preimage (Homeomorph.addRight _).continuous
  have hv (p : ℕ × ℚ) : Dense (U p) :=
    (hd p.1).preimage (Homeomorph.addRight _).isOpenMap
  obtain ⟨d, hd'⟩ := (dense_iInter_of_isOpen hu hv).nonempty
  let e : S → ℝ := fun x => x.val - d
  have he : IsEmbedding e := (Homeomorph.subRight d).isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨_, he.codRestrict {x | ∀ q : ℚ, x ≠ (q : ℝ)} ?_⟩
  intro x q hq
  apply disjoint_left.mp hS x.property
  refine mem_iInter.mpr fun i => ?_
  have hx : d + (q : ℝ) ∈ D i := mem_iInter.mp hd' (i, q)
  rw [← hq, show d + e x = x.val by dsimp [e]; abel] at hx
  exact hx

private theorem diagonal_map {Y : Type} [TopologicalSpace Y] {e : X → Y}
    (he : Continuous e) (hs : Surjective e) (h : Diagonal X) : Diagonal Y := by
  intro f hf
  let g (n m : ℕ) : CpSpace X := ⟨(f n m).val ∘ e, (f n m).property.comp he⟩
  obtain ⟨k, hk⟩ := h g fun n => (pointwise _).mpr fun x => (pointwise _).mp (hf n) (e x)
  refine ⟨k, (pointwise _).mpr fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  exact (pointwise _).mp hk x

private theorem select_gamma {A : ℕ → Set (Set X)} (hA : ∀ n, A n ∈ gammaCovers X)
    (h : ∀ U : ℕ → ℕ → Set X, (∀ n m, U n m ∈ A n) →
      (∀ n x, ∀ᶠ m in atTop, x ∈ U n m) →
        ∃ k : ℕ → ℕ, ∀ x, ∀ᶠ n in atTop, x ∈ U n (k n)) :
    ∃ V : ℕ → Set X, (∀ n, V n ∈ A n) ∧ range V ∈ gammaCovers X := by
  let U (n m : ℕ) := ((hA n).2.infinite.natEmbedding _ m).val
  have hu (n m : ℕ) : U n m ∈ A n := ((hA n).2.infinite.natEmbedding _ m).property
  have ht (n : ℕ) (x : X) : ∀ᶠ m in atTop, x ∈ U n m := by
    have hi : Injective (U n) :=
      Subtype.val_injective.comp ((hA n).2.infinite.natEmbedding _).injective
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact (((hA n).2.finite_missing x).preimage hi.injOn).subset fun m hm => ⟨hu n m, hm⟩
  obtain ⟨k, hk⟩ := h U hu ht
  let V (n : ℕ) := U n (k n)
  have hne (n : ℕ) : V n ≠ univ := fun e => (hA n).1.not_univ (e ▸ hu n (k n))
  have hr := family_range (y := univ) (p := fun (x : X) s => x ∈ s)
    (fun _ hs => not_forall.mp (mt eq_univ_of_forall hs)) hne hk
  have hc : IsCover (range V) := by
    refine ⟨range_nonempty _, fun x => ?_, hr.2.2.1⟩
    obtain ⟨n, hn⟩ := (hk x).exists
    exact ⟨_, mem_range_self n, hn⟩
  refine ⟨V, fun n => hu n _, ⟨hc, ?_⟩, hc, hr.2.1, hr.2.2.2⟩
  rintro _ ⟨n, rfl⟩
  exact (hA n).1.isOpen _ (hu n _)

private theorem transfer {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (h : Diagonal X)
    (hY : Infinite Y → Diagonal Y → SelectionS1 (gammaCovers Y) (gammaCovers Y)) :
    SelectionS1 (gammaCovers X) (gammaCovers X) := by
  intro A hA
  have : Infinite X := by
    by_contra! hfinite
    exact (hA 0).2.infinite (toFinite _)
  have hs := hY (Infinite.of_injective _ e.injective) (diagonal_map e.continuous e.surjective h)
  refine select_gamma hA fun U hu ht => ?_
  obtain ⟨k, hk⟩ := gamma_sequence hs (fun n m => e.symm ⁻¹' U n m)
    (fun n m => ((hA n).1.isOpen _ (hu n m)).preimage e.symm.continuous)
    (fun n x => ht n (e.symm x))
  exact ⟨k, fun x => by simpa using hk (e x)⟩

/-- Restriction to infinite sets of irrationals gives an equivalent selection question. -/
public theorem irrationals_iff_selection :
    CpTheoryAndFunctionSpaces.CpSelectionS1GammaZeroEquivS1Gamma ↔
      SelectionAndReals.S1Gamma0Gamma0CpEquivS1GammaGamma := by
  rw [← wqn_iff_selection]
  constructor
  · intro h S hs
    have hd := diagonal_of_wqn hs
    obtain ⟨e, he⟩ := into_irrationals hd
    exact transfer he.toHomeomorph hd fun hi => (h (range e) hi).mp
  · intro h S _
    refine ⟨fun hs => ?_, diagonal_of_gamma⟩
    have he : IsEmbedding (fun x : S => x.val.val) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact transfer he.toHomeomorph hs fun _ hy => h _ (wqn_of_diagonal hy)


private def ClopenSelection (X : Type) [TopologicalSpace X] : Prop :=
  SelectionS1 {A ∈ gammaCovers X | ∀ s ∈ A, IsClopen s} (gammaCovers X)

private theorem clopen_of_diagonal (h : Diagonal X) : ClopenSelection X := by
  classical
  intro A hA
  refine select_gamma (fun n => (hA n).1) fun U hu ht => ?_
  let g (n m : ℕ) : CpSpace X :=
    ⟨(U n m).piecewise (fun _ => 0) (fun _ => 1),
     continuous_piecewise (by simp [((hA n).2 _ (hu n m)).frontier_eq])
       continuousOn_const continuousOn_const⟩
  have hg (n : ℕ) : Tendsto (g n) atTop (𝓝 (zeroFn X)) := by
    refine (pointwise _).mpr fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [ht n x] with m hm
    simp [g, hm]
  obtain ⟨k, hk⟩ := h g hg
  refine ⟨k, fun x => ?_⟩
  filter_upwards [((pointwise _).mp hk x).eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra hnx
  simp [g, hnx] at hn

private theorem clopen_between [NormalSpace X] (hz : StronglyZeroDimensional X)
    {F U : Set X} (hf : IsClosed F) (hu : IsOpen U) (hfu : F ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ F ⊆ V ∧ V ⊆ U := by
  obtain ⟨g, hg, hg', -⟩ := exists_continuous_zero_one_of_isClosed hf hu.isClosed_compl
    (disjoint_compl_right.mono_left hfu)
  let f : Fin 2 → C(X, ℝ) := ![g, 1 - g]
  have hc : (⋃ i, {x | f i x ≠ 0}) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases h : g x = 0
    · exact ⟨1, by simp [f, h]⟩
    · exact ⟨0, h⟩
  obtain ⟨m, W, hw, he⟩ := hz 2 f hc
  let I := {j : Fin m | W j ⊆ U}
  refine ⟨⋃ j ∈ I, W j, (toFinite I).isClopen_biUnion (fun j _ => (hw j).1), ?_,
    iUnion₂_subset fun _ hj => hj⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (he.symm ▸ mem_univ x)
  refine mem_iUnion₂.mpr ⟨j, ?_, hj⟩
  obtain ⟨i, hi⟩ := (hw j).2
  fin_cases i
  · exact (hi hj (hg hx)).elim
  · intro y hy
    by_contra hn
    have : g y = 1 := hg' hn
    exact hi hy (by simp [f, this])

private theorem diagonal_of_clopen [NormalSpace X] (hz : StronglyZeroDimensional X)
    (h : ClopenSelection X) : Diagonal X := by
  intro f hf
  have hh (n : ℕ) : 0 < height n / 2 := half_pos (height_pos n)
  choose V hc hv hv' using fun n m =>
    clopen_between hz (isClosed_le (f n m).property.abs
      (continuous_const (y := height n / 2)))
      (isOpen_lt (f n m).property.abs (continuous_const (y := height n)))
      (fun _ hx => lt_of_le_of_lt hx (half_lt_self (height_pos n)))
  have he (n : ℕ) (x : X) : ∀ᶠ m in atTop, x ∈ V n m := by
    filter_upwards [abs_lt_iff_tendsto.mp ((pointwise _).mp (hf n) x) _ (hh n)] with m hm
    exact hv n m hm.le
  obtain ⟨k, hk⟩ := sequence_of_subfamily IsClopen h V (fun n m => ⟨(hc n m).isOpen, hc n m⟩) he
  refine ⟨k, (pointwise _).mpr fun x => abs_lt_iff_tendsto.mpr fun ε hε => ?_⟩
  filter_upwards [hk x, height_lim.eventually (gt_mem_nhds hε)] with n hn hn'
  exact lt_trans (hv' n _ hn) hn'

private theorem clopen_union [PerfectlyNormalSpace X] (hz : StronglyZeroDimensional X)
    {U : Set X} (hu : IsOpen U) : ∃ V : ℕ → Set X, (∀ i, IsClopen (V i)) ∧ U = ⋃ i, V i := by
  obtain ⟨W, ho, he⟩ := hu.isClosed_compl.isGδ.eq_iInter_nat
  have hs (i : ℕ) : (W i)ᶜ ⊆ U := by
    intro x hx
    by_contra hn
    exact hx (mem_iInter.mp (he ▸ (show x ∈ Uᶜ from hn)) i)
  choose V hc hv hv' using fun i => clopen_between hz (ho i).isClosed_compl hu (hs i)
  refine ⟨V, hc, Subset.antisymm ?_ (iUnion_subset hv')⟩
  intro x hx
  by_contra hn
  have hmem : x ∈ ⋂ i, W i :=
    mem_iInter.mpr fun i => by_contra fun hi => hn (mem_iUnion.mpr ⟨i, hv i hi⟩)
  rw [← he] at hmem
  exact hmem hx

private theorem threshold (h : Diagonal X) {g : X → ℝ} (hg : Continuous g)
    (r : ℝ) (hr : 0 < r) :
    ∃ c ∈ Ioo 0 r, IsClopen {x | c < g x} := by
  obtain ⟨D, ho, hd, hD⟩ := dense_opens
    (diagonal_map hg.rangeFactorization rangeFactorization_surjective h)
  obtain ⟨c, hc, hcd⟩ := (dense_iInter_of_isOpen ho hd).inter_open_nonempty
    _ isOpen_Ioo (nonempty_Ioo.mpr hr)
  have hne (x : X) : c ≠ g x := fun e => disjoint_left.mp hD ⟨x, e.symm⟩ hcd
  refine ⟨c, hc, ?_, isOpen_lt continuous_const hg⟩
  have he : {x | c < g x} = {x | c ≤ g x} := by
    ext x
    change c < g x ↔ c ≤ g x
    exact ⟨le_of_lt, fun hx => lt_of_le_of_ne hx (hne x)⟩
  rw [he]
  exact isClosed_le continuous_const hg

private theorem strong_of_diagonal (h : Diagonal X) : StronglyZeroDimensional X := by
  intro k f hf
  let d (x : X) := ∑ i, |f i x|
  have hd (x : X) : 0 < d x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hf.symm ▸ mem_univ x)
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩
  let g (i : Fin k) (x : X) := |f i x| / d x
  have hg (i : Fin k) : Continuous (g i) :=
    (f i).continuous.abs.div (continuous_finsetSum _ fun j _ => (f j).continuous.abs)
      fun x => (hd x).ne'
  choose c hc hcl using fun i => threshold h (hg i) _ (height_pos k)
  refine ⟨k, fun i => {x | c i < g i x}, fun i => ⟨hcl i, i, ?_⟩, eq_univ_of_forall ?_⟩
  · intro x hx he
    have hp : 0 < g i x := (hc i).1.trans hx
    simp [g, he] at hp
  · intro x
    by_contra hn
    have hsum : (∑ i, g i x) ≤ ∑ _i : Fin k, height k := by
      apply Finset.sum_le_sum
      intro i _
      have hix : ¬ c i < g i x := fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
      exact (not_lt.mp hix).trans (hc i).2.le
    have he : (∑ i, g i x) = 1 := by
      dsimp [g]
      rw [← Finset.sum_div]
      exact div_self (hd x).ne'
    rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      height, ← mul_div_assoc, mul_one] at hsum
    exact (div_lt_one (by positivity : 0 < (k : ℝ) + 1)).mpr (lt_add_one _) |>.not_ge hsum

private theorem real_code (V : ℕ → Set X) (hV : ∀ i, IsClopen (V i)) :
    ∃ (f : X → ℝ) (W : ℕ → Set ℝ), Continuous f ∧ (∀ i, IsOpen (W i)) ∧
      ∀ i, f ⁻¹' W i = V i := by
  classical
  let c (x : X) (i : ℕ) := if x ∈ V i then true else false
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    exact continuous_piecewise (s := V i) (by simp [(hV i).frontier_eq])
      continuousOn_const continuousOn_const
  let e (b : ℕ → Bool) := (cantorSetHomeomorphNatToBool.symm b).val
  have he : IsEmbedding e :=
    IsEmbedding.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isEmbedding
  choose W hw hw' using fun i : ℕ => he.isInducing.isOpen_iff.mp
    ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply i))
  refine ⟨e ∘ c, W, he.continuous.comp hc, hw, fun i => ?_⟩
  rw [preimage_comp, hw' i]
  ext x
  simp [c]

private theorem code_rows [PerfectlyNormalSpace X] (hz : StronglyZeroDimensional X)
    (U : ℕ → ℕ → Set X) (ho : ∀ n m, IsOpen (U n m)) :
    ∃ (S : Set ℝ) (e : X → S) (W : ℕ → ℕ → Set S), Continuous e ∧ Surjective e ∧
      (∀ n m, IsOpen (W n m)) ∧ ∀ n m, e ⁻¹' W n m = U n m := by
  choose V hc hv using fun n m => clopen_union hz (ho n m)
  let t (i : ℕ) := V (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1
    (Nat.unpair (Nat.unpair i).2).2
  obtain ⟨f, A, hf, ha, ha'⟩ := real_code t fun _ => hc _ _ _
  let W (n m : ℕ) := ⋃ i, A (Nat.pair n (Nat.pair m i))
  refine ⟨range f, rangeFactorization f, fun n m => Subtype.val ⁻¹' W n m,
    hf.rangeFactorization, rangeFactorization_surjective,
    fun n m => (isOpen_iUnion fun _ => ha _).preimage continuous_subtypeVal, fun n m => ?_⟩
  change f ⁻¹' W n m = U n m
  simp only [W, preimage_iUnion, ha', t, Nat.unpair_pair, ← hv]

/-- The perfectly normal strongly zero-dimensional version is equivalent to the
selection question on real subspaces. -/
public theorem clopen_iff_selection :
    ScheepersConjecturePerfectlyNormalWqnImpliesS1GammaGamma ↔
      SelectionAndReals.S1Gamma0Gamma0CpEquivS1GammaGamma := by
  rw [← wqn_iff_selection]
  constructor
  · intro h S hs
    have hd := diagonal_of_wqn hs
    exact h S inferInstance (strong_of_diagonal hd) (clopen_of_diagonal hd)
  · intro h X _ hp hz hc A hA
    have hd := diagonal_of_clopen hz hc
    refine select_gamma hA fun U hu ht => ?_
    obtain ⟨S, e, W, he, hs, hw, hpre⟩ :=
      code_rows hz U fun n m => (hA n).1.isOpen _ (hu n m)
    have hy (n : ℕ) (y : S) : ∀ᶠ m in atTop, y ∈ W n m := by
      obtain ⟨x, rfl⟩ := hs y
      filter_upwards [ht n x] with m hm
      exact show x ∈ e ⁻¹' W n m by rwa [hpre]
    obtain ⟨k, hk⟩ := gamma_sequence (h S (wqn_of_diagonal (diagonal_map he hs hd))) W hw hy
    refine ⟨k, fun x => ?_⟩
    filter_upwards [hk (e x)] with n hn
    rw [← hpre]
    exact hn

end TopologyByExample.OpenProblems.Resolved.ScheepersWqn
