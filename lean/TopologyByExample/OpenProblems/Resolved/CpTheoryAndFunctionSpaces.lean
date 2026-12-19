/-
Copyright (c) 2026 David R. MacIver, contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov, Deklan Webster, Lucas Wiman, David R. MacIver
-/
module

import Mathlib.Data.Finsupp.Interval
import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Metrizable.Basic
public import TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces
import TopologyByExample.Spaces.SequentialFan
import TopologyByExample.Theorems.CpCountability
import TopologyByExample.Theorems.TinyBundle011

/-!
# Consolidated module `TopologyByExample.OpenProblems.Resolved.CpTheoryAndFunctionSpaces`

Consolidated from 8 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: CpDimensionQuotients/Pullback.lean
section _Consolidated_001

/-!
# Pullback of pointwise function spaces along quotient maps

Pullback identifies the function space of a quotient with the closed set of functions
constant on its fibers. A homeomorphism respecting these two closed sets descends to
a homeomorphism between the quotient function spaces.

This file was written by Codex (OpenAI's AI model) working under the direction of Evgenii Pavlov.
-/

@[expose] public section

open Set Function Topology TopologyByExample.OpenProblems

namespace TopologyByExample.OpenProblems.Solutions.CpDimensionQuotients

variable {X Y K L : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace L]

/-- Pull a pointwise continuous real function back along a continuous map. -/
def pull (q : C(X, K)) (f : CpSpace K) : CpSpace X := ⟨f.val ∘ q, f.prop.comp q.continuous⟩

/-- Evaluation at a fixed base point is continuous in the pointwise topology. -/
theorem ceval (x : X) : Continuous (fun f : CpSpace X ↦ f.val x) :=
  (continuous_apply x).comp continuous_subtypeVal

/-- Pullback is continuous for the pointwise topologies. -/
theorem continuous_pull (q : C(X, K)) : Continuous (pull q) :=
  (continuous_pi (fun x ↦ ceval (q x))).subtype_mk _

/-- A function factors through a quotient if and only if it is constant on every fiber. -/
theorem mem_pull_iff (q : C(X, K)) (hq : IsQuotientMap q) (g : CpSpace X) :
    g ∈ range (pull q) ↔ ∀ a b, q a = q b → g.val a = g.val b := by
  constructor
  · rintro ⟨f, rfl⟩ a b h; exact congrArg f.val h
  · intro h
    let s := surjInv hq.surjective
    have hs : RightInverse s q := rightInverse_surjInv _
    let f := g.val ∘ s
    have he : f ∘ q = g.val := funext fun x ↦ h _ _ (hs (q x))
    exact ⟨⟨f, hq.continuous_iff.mpr (he ▸ g.prop)⟩, Subtype.ext he⟩

/-- Functions factoring through a quotient form a closed subspace. -/
theorem closed_pull (q : C(X, K)) (hq : IsQuotientMap q) : IsClosed (range (pull q)) := by
  have hr : range (pull q) = {g | ∀ a b : X, q a = q b → g.val a = g.val b} :=
    Set.ext (mem_pull_iff q hq)
  rw [hr]
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter (fun a ↦ isClosed_iInter (fun b ↦ isClosed_iInter
    (fun _ ↦ isClosed_eq (ceval a) (ceval b))))

/-- Identify the quotient function space with the subspace of functions factoring through it. -/
noncomputable def equil (q : C(X, K)) (hq : IsQuotientMap q) :
    CpSpace K ≃ₜ range (pull q) := by
  let s := surjInv hq.surjective
  have hs : RightInverse s q := rightInverse_surjInv _
  let inv (f : range (pull q)) : CpSpace K :=
    ⟨f.val.val ∘ s, hq.continuous_iff.mpr (by
      have he : (f.val.val ∘ s) ∘ q = f.val.val := funext fun x ↦
        (mem_pull_iff q hq f.val).mp f.prop _ _ (hs (q x))
      rw [he]; exact f.val.prop)⟩
  refine ⟨⟨fun f ↦ ⟨_, mem_range_self (f := pull q) f⟩, inv, fun f ↦ ?_, fun f ↦ ?_⟩,
    (continuous_pull q).subtype_mk _,
    (continuous_pi fun y ↦ (ceval (s y)).comp continuous_subtypeVal).subtype_mk _⟩
  · exact Subtype.ext (funext fun y ↦ congrArg f.val (hs y))
  · exact Subtype.ext (Subtype.ext (funext fun x ↦
      (mem_pull_iff q hq f.val).mp f.prop _ _ (hs (q x))))

/-- A homeomorphism carrying one pullback subspace onto the other induces
t-equivalence of the quotients. -/
theorem quotient_t_equivalent (q : C(X, K)) (r : C(Y, L))
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) (e : CpSpace X ≃ₜ CpSpace Y)
    (he : e '' range (pull q) = range (pull r)) : AreTEquivalent K L :=
  ⟨(equil q hq).trans ((e.image _).trans ((Homeomorph.setCongr he).trans (equil r hr).symm))⟩

end TopologyByExample.OpenProblems.Solutions.CpDimensionQuotients

end
end _Consolidated_001

-- Source: TbeOp0155.lean
section _Consolidated_002

/-!
# TBE-OP-0155: A non-Corson compactum with all iterated `C_{p,n}(X)` Lindelöf

This module disproves `CpTheoryAndFunctionSpaces.CompactIteratedCpLindelofImpliesCorson`
(Gul'ko's problem, van Mill–Reed 1990, Ch. 31, Problem 27, p. 610) in pure ZFC, formalizing
the construction and theorem of G. A. Sokolov (*Lindelöf property and the iterated continuous
function spaces*, Fund. Math. 143 (1993), 87–95).

## Proof Overview

1. Using an Ulam matrix on `OmegaOne`, construct a bistationary subset `statA` of limit ordinals
   in `OmegaOne` (`statA` and `statAᶜ` are both stationary) and prove Fodor's pressing-down lemma.
2. Fix a strictly increasing ladder of successor ordinals converging to each `α ∈ statA`,
   forming a locally compact Hausdorff space `YSpace` (`Succ(ω₁) ⊔ statA`) and its one-point
   compactification `KSpace := OnePoint YSpace` (compact Hausdorff, hence `T35Space`).
3. Fodor's lemma and countable-support pigeonhole show `¬ CorsonCompactSpace KSpace`.
4. Define Sokolov's class `InSokolovClass X`: spaces whose finite powers are Lindelöf and
   countably tight and which admit continuous retractions onto spaces with countable networks
   preserving any countable family of closed subsets of finite powers.
5. Prove Sokolov's theorem `InSokolovClass X → InSokolovClass (CpSpace X)` via dual retractions,
   Arhangel'skii–Pytkeev countable tightness, and countable networks.
6. Prove `InSokolovClass KSpace` via direct countable tightness at `∞`, Malykhin's compact
   product lemma, and clubness of the invariance set for the truncation retractions `truncRetract γ`
   intersected with stationary `statAᶜ`.
7. By induction and homeomorphism invariance of `InSokolovClass`, every iterated `C_p`-chain
   starting at `KSpace` consists entirely of Lindelöf spaces.

This file was written by Antigravity (Google's AI model) working under the direction of
Evgenii Pavlov.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TopologicalSpace Order
open TopologyByExample TopologyByExample.OpenProblems
open TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0155

/-! ### 1. Clubs, stationary sets, Fodor's lemma, and bistationary set on `OmegaOne` -/

private def IsClub (C : Set OmegaOne) : Prop :=
  IsClosed C ∧ ¬ BddAbove C

private def IsStationary (S : Set OmegaOne) : Prop :=
  ∀ C : Set OmegaOne, IsClub C → (C ∩ S).Nonempty

private def IsSuccOrd (β : OmegaOne) : Prop :=
  ∃ γ : OmegaOne, β = Order.succ γ

private def IsLimOrd (α : OmegaOne) : Prop :=
  α ≠ ⊥ ∧ ∀ β < α, Order.succ β < α

private lemma not_isSuccOrd_of_isLimOrd {α : OmegaOne} (h : IsLimOrd α) : ¬ IsSuccOrd α := by
  rintro ⟨γ, rfl⟩
  exact lt_irrefl (Order.succ γ) (h.2 γ (Order.lt_succ γ))

private lemma isClub_Ioi (α : OmegaOne) : IsClub (Ioi α) := by
  refine ⟨?_, fun ⟨M, hM⟩ => ?_⟩
  · have heq : Ioi α = (Iic α)ᶜ := by ext x; simp only [mem_Ioi, compl_Iic]
    rw [heq]
    exact (OmegaOne.isOpen_Iic α).isClosed_compl
  · obtain ⟨β, hβ⟩ := exists_gt (max α M)
    exact not_lt_of_ge (hM ((le_max_left α M).trans_lt hβ)) ((le_max_right α M).trans_lt hβ)

private lemma isClub_iInter_nat {C : ℕ → Set OmegaOne} (hC : ∀ n, IsClub (C n)) :
    IsClub (⋂ n : ℕ, C n) := by
  refine ⟨isClosed_iInter fun n => (hC n).1, ?_⟩
  rw [not_bddAbove_iff]
  intro α₀
  have hnext : ∀ (k : ℕ) (x : OmegaOne), ∃ y ∈ C (Nat.unpair k).1, x < y := fun k x =>
    not_bddAbove_iff.mp (hC (Nat.unpair k).1).2 x
  let seq : ℕ → OmegaOne := Nat.rec α₀ fun k prev => Classical.choose (hnext k prev)
  have hseq_gt : ∀ k, seq k < seq (k + 1) := fun k => (Classical.choose_spec (hnext k (seq k))).2
  have hseq_mem : ∀ k, seq (k + 1) ∈ C (Nat.unpair k).1 := fun k =>
    (Classical.choose_spec (hnext k (seq k))).1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_gt
  have hbdd : BddAbove (range seq) := OmegaOne.bddAbove_of_countable (countable_range seq)
  let δ : OmegaOne := ⨆ k, seq k
  have hlim : Tendsto seq atTop (𝓝 δ) := tendsto_atTop_ciSup hseq_mono.monotone hbdd
  refine ⟨δ, mem_iInter.mpr fun n => ?_, ?_⟩
  · have hsub_atTop : Tendsto (fun j : ℕ => Nat.pair n j + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun j hj => by
        have hle : j ≤ Nat.pair n j := Nat.right_le_pair n j
        omega⟩
    have hsub_tend : Tendsto (fun j => seq (Nat.pair n j + 1)) atTop (𝓝 δ) :=
      hlim.comp hsub_atTop
    refine (hC n).1.mem_of_tendsto hsub_tend (Eventually.of_forall fun j => ?_)
    have := hseq_mem (Nat.pair n j)
    simpa only [Nat.unpair_pair] using this
  · exact (hseq_gt 0).trans_le (le_ciSup hbdd 1)

private lemma isClub_inter {C₁ C₂ : Set OmegaOne} (h₁ : IsClub C₁) (h₂ : IsClub C₂) :
    IsClub (C₁ ∩ C₂) := by
  let F : ℕ → Set OmegaOne := fun n => if n = 0 then C₁ else C₂
  have heq : C₁ ∩ C₂ = ⋂ n, F n := by
    ext x
    simp only [mem_inter_iff, mem_iInter, F]
    constructor
    · rintro ⟨hx1, hx2⟩ n; split_ifs <;> assumption
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  rw [heq]
  exact isClub_iInter_nat fun n => by dsimp only [F]; split_ifs <;> assumption

private lemma isClub_countable_iInter {ι : Type} [Countable ι] {C : ι → Set OmegaOne}
    (hC : ∀ i, IsClub (C i)) : IsClub (⋂ i, C i) := by
  by_cases hne : Nonempty ι
  · rcases exists_surjective_nat ι with ⟨e, he⟩
    have heq : (⋂ i, C i) = ⋂ n : ℕ, C (e n) := by
      ext x
      simp only [mem_iInter]
      constructor
      · intro h n; exact h (e n)
      · intro h i; rcases he i with ⟨n, rfl⟩; exact h n
    rw [heq]
    exact isClub_iInter_nat fun n => hC (e n)
  · have heq : (⋂ i, C i) = univ := by
      ext x; simp only [mem_iInter, mem_univ, iff_true]
      intro i; exact False.elim (hne ⟨i⟩)
    rw [heq]
    refine ⟨isClosed_univ, fun ⟨M, hM⟩ => ?_⟩
    exact not_lt_of_ge (hM (mem_univ (Order.succ M))) (Order.lt_succ M)

private lemma isClub_limOrd : IsClub {α : OmegaOne | IsLimOrd α} := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro α hα
    simp only [mem_compl_iff, mem_ofPred_eq, IsLimOrd, not_and_or, not_not] at hα
    rcases hα with rfl | hnot
    · have hopen : IsOpen ({⊥} : Set OmegaOne) := by
        have : ({⊥} : Set OmegaOne) = Iic ⊥ := by ext x; simp only [mem_singleton_iff, Iic_bot]
        rw [this]
        exact OmegaOne.isOpen_Iic ⊥
      refine Filter.mem_of_superset (hopen.mem_nhds rfl) ?_
      intro x hx
      rw [mem_singleton_iff.mp hx]
      simp only [IsLimOrd, ne_eq, mem_compl_iff, mem_ofPred_eq, not_true_eq_false, not_lt_bot,
          imp_self, implies_true, and_true, not_false_eq_true]
    · push Not at hnot
      rcases hnot with ⟨β, hβα, hle⟩
      have heq : Order.succ β = α := le_antisymm (Order.succ_le_of_lt hβα) hle
      have hopen : IsOpen ({α} : Set OmegaOne) := by
        have hset : ({α} : Set OmegaOne) = Ioi β ∩ Iic α := by
          ext x
          simp only [mem_singleton_iff, mem_inter_iff, mem_Ioi, mem_Iic]
          constructor
          · rintro rfl; exact ⟨hβα, le_rfl⟩
          · rintro ⟨h1, h2⟩; exact le_antisymm h2 (heq ▸ Order.succ_le_of_lt h1)
        rw [hset]
        exact isOpen_Ioi.inter (OmegaOne.isOpen_Iic α)
      refine Filter.mem_of_superset (hopen.mem_nhds rfl) ?_
      intro x hx
      rw [mem_singleton_iff.mp hx]
      intro hlim
      exact lt_irrefl α (heq ▸ hlim.2 β hβα)
  · rw [not_bddAbove_iff]
    intro α₀
    let seq : ℕ → OmegaOne := fun n => Order.succ^[n] α₀
    have hgt : ∀ n, seq n < seq (n + 1) := fun n => by
      simp only [seq, Function.iterate_succ_apply']
      exact Order.lt_succ _
    have hbdd : BddAbove (range seq) := OmegaOne.bddAbove_of_countable (countable_range seq)
    let δ : OmegaOne := ⨆ n, seq n
    have hα₀lt : α₀ < δ := (hgt 0).trans_le (le_ciSup hbdd 1)
    refine ⟨δ, ⟨ne_of_gt (bot_le.trans_lt hα₀lt), fun β hβ => ?_⟩, hα₀lt⟩
    have hlt : ∃ n, β < seq n := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (ciSup_le hall) hβ
    rcases hlt with ⟨n, hn⟩
    exact (Order.succ_le_of_lt hn).trans_lt ((hgt n).trans_le (le_ciSup hbdd (n + 1)))

private lemma stationary_uncountable {S : Set OmegaOne} (hS : IsStationary S) : ¬ S.Countable := by
  intro hcnt
  obtain ⟨M, hM⟩ := OmegaOne.bddAbove_of_countable hcnt
  obtain ⟨x, hx1, hx2⟩ := hS (Ioi M) (isClub_Ioi M)
  exact not_lt_of_ge (hM hx2) hx1

/-- Fodor's pressing-down lemma on `OmegaOne`. -/
private lemma fodor_lemma {S : Set OmegaOne} (hS : IsStationary S) {g : OmegaOne → OmegaOne}
    (hreg : ∀ α ∈ S, g α < α) :
    ∃ β : OmegaOne, IsStationary {α ∈ S | g α = β} := by
  by_contra hnone
  push Not at hnone
  have hex : ∀ β : OmegaOne, ∃ C : Set OmegaOne, IsClub C ∧ Disjoint C {α ∈ S | g α = β} := by
    intro β
    have hns : ¬ IsStationary {α ∈ S | g α = β} := hnone β
    simp only [IsStationary, not_forall] at hns
    rcases hns with ⟨C, hC, hempty⟩
    exact ⟨C, hC, Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)⟩
  choose C hC hdisj using hex
  let Δ : Set OmegaOne := {α : OmegaOne | ∀ β < α, α ∈ C β}
  have hΔ : IsClub Δ := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro α hα
      simp only [Δ, mem_compl_iff, mem_ofPred_eq] at hα
      push Not at hα
      rcases hα with ⟨β, hβα, hαC⟩
      have hopen : IsOpen ((C β)ᶜ ∩ Ioi β) := (hC β).1.isOpen_compl.inter isOpen_Ioi
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨hαC, hβα⟩) ?_
      intro x ⟨hx1, hx2⟩ hxΔ
      exact hx1 (hxΔ β hx2)
    · rw [not_bddAbove_iff]
      intro α₀
      have hbelow : ∀ γ : OmegaOne, IsClub (⋂ β : Iio γ, C β.val) := fun γ => by
        have : Countable (Iio γ) := (OmegaOne.countable_Iio γ).to_subtype
        exact isClub_countable_iInter fun β => hC β.val
      have hstep : ∀ γ : OmegaOne, ∃ δ ∈ ⋂ β : Iio γ, C β.val, γ < δ := fun γ =>
        not_bddAbove_iff.mp (hbelow γ).2 γ
      let seq : ℕ → OmegaOne := Nat.rec (Order.succ α₀) fun _ prev => Classical.choose (hstep prev)
      have hgt : ∀ n, seq n < seq (n + 1) := fun n => (Classical.choose_spec (hstep (seq n))).2
      have hmem : ∀ n (β : OmegaOne), β < seq n → seq (n + 1) ∈ C β := fun n β hβ =>
        mem_iInter.mp (Classical.choose_spec (hstep (seq n))).1 ⟨β, hβ⟩
      have hmono : StrictMono seq := strictMono_nat_of_lt_succ hgt
      have hbdd : BddAbove (range seq) := OmegaOne.bddAbove_of_countable (countable_range seq)
      let δ : OmegaOne := ⨆ n, seq n
      have hlim : Tendsto seq atTop (𝓝 δ) := tendsto_atTop_ciSup hmono.monotone hbdd
      refine ⟨δ, ?_, (Order.lt_succ α₀).trans_le (le_ciSup hbdd 0)⟩
      intro β hβ
      have hexN : ∃ N, β < seq N := by
        by_contra hall
        push Not at hall
        exact not_lt_of_ge (ciSup_le hall) hβ
      rcases hexN with ⟨N, hN⟩
      have hsub_atTop : Tendsto (fun n : ℕ => n + N + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M => ⟨M, fun n hn => by omega⟩
      have hshift : Tendsto (fun n => seq (n + N + 1)) atTop (𝓝 δ) :=
        hlim.comp hsub_atTop
      refine (hC β).1.mem_of_tendsto hshift (Eventually.of_forall fun n => ?_)
      exact hmem (n + N) β (hN.trans_le (hmono.monotone (by omega)))
  rcases hS Δ hΔ with ⟨α, hαΔ, hαS⟩
  exact Set.disjoint_left.mp (hdisj (g α)) (hαΔ (g α) (hreg α hαS)) ⟨hαS, rfl⟩

/-- Ulam's theorem: there exist two disjoint stationary subsets of `OmegaOne`. -/
private lemma exists_disjoint_stationary :
    ∃ S₁ S₂ : Set OmegaOne, IsStationary S₁ ∧ IsStationary S₂ ∧ Disjoint S₁ S₂ := by
  have hinj : ∀ ξ : OmegaOne, ∃ f : Iio ξ → ℕ, Function.Injective f := fun ξ => by
    have : Countable (Iio ξ) := (OmegaOne.countable_Iio ξ).to_subtype
    exact Countable.exists_injective_nat (Iio ξ)
  choose f hf using hinj
  let U : OmegaOne → ℕ → Set OmegaOne := fun α n =>
    {ξ : OmegaOne | ∃ h : α < ξ, f ξ ⟨α, h⟩ = n}
  have hstat : ∀ α : OmegaOne, ∃ n : ℕ, IsStationary (U α n) := by
    intro α
    by_contra hnone
    push Not at hnone
    have hex : ∀ n : ℕ, ∃ C : Set OmegaOne, IsClub C ∧ Disjoint C (U α n) := by
      intro n
      have hns := hnone n
      simp only [IsStationary, not_forall] at hns
      rcases hns with ⟨C, hC, hempty⟩
      exact ⟨C, hC, Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)⟩
    choose C hC hdisj using hex
    have hclub : IsClub (Ioi α ∩ ⋂ n : ℕ, C n) :=
      isClub_inter (isClub_Ioi α) (isClub_iInter_nat hC)
    rcases not_bddAbove_iff.mp hclub.2 α with ⟨ξ, ⟨hαξ, hξC⟩, _⟩
    exact Set.disjoint_left.mp (hdisj (f ξ ⟨α, hαξ⟩)) (mem_iInter.mp hξC _) ⟨hαξ, rfl⟩
  choose g hg using hstat
  have hnotinj : ¬ Function.Injective g := fun hinjg =>
    not_countable (α := OmegaOne) (Function.Injective.countable hinjg)
  simp only [Function.Injective, not_forall] at hnotinj
  rcases hnotinj with ⟨α₁, α₂, heqg, hne⟩
  refine ⟨U α₁ (g α₁), U α₂ (g α₂), hg α₁, hg α₂, Set.disjoint_left.mpr ?_⟩
  rintro ξ ⟨h1, hf1⟩ ⟨h2, hf2⟩
  have hsub : (⟨α₁, h1⟩ : Iio ξ) = ⟨α₂, h2⟩ := hf ξ (hf1.trans (heqg.trans hf2.symm))
  exact hne (congrArg Subtype.val hsub)

/-- Bistationary subset `statA` of limit ordinals in `OmegaOne`. -/
private def statA : Set OmegaOne :=
  (Classical.choose exists_disjoint_stationary) ∩ {α : OmegaOne | IsLimOrd α}

private lemma statA_subset_limOrd : statA ⊆ {α : OmegaOne | IsLimOrd α} :=
  inter_subset_right

private lemma isStationary_statA : IsStationary statA := by
  intro C hC
  have hS₁ : IsStationary (Classical.choose exists_disjoint_stationary) :=
    (Classical.choose_spec (Classical.choose_spec exists_disjoint_stationary)).1
  rcases hS₁ (C ∩ {α | IsLimOrd α}) (isClub_inter hC isClub_limOrd) with ⟨x, ⟨hxC, hxLim⟩, hxS₁⟩
  exact ⟨x, hxC, hxS₁, hxLim⟩

private lemma isStationary_statA_compl : IsStationary statAᶜ := by
  intro C hC
  have hspec := Classical.choose_spec (Classical.choose_spec exists_disjoint_stationary)
  rcases hspec.2.1 C hC with ⟨x, hxC, hxS₂⟩
  exact ⟨x, hxC, fun hxA => Set.disjoint_left.mp hspec.2.2 hxA.1 hxS₂⟩

/-! ### 2. Ladder system, `YSpace`, and Sokolov's compactum `KSpace := OnePoint YSpace` -/

private lemma exists_ladder {α : OmegaOne} (hα : IsLimOrd α) :
    ∃ f : ℕ → OmegaOne, StrictMono f ∧ (∀ n, IsSuccOrd (f n)) ∧ (∀ n, f n < α) ∧
      (∀ β < α, ∃ n, β < f n) := by
  have : Nonempty (Iio α) := ⟨⟨⊥, bot_le.trans_lt (lt_of_le_of_ne bot_le hα.1.symm)⟩⟩
  have : Countable (Iio α) := (OmegaOne.countable_Iio α).to_subtype
  rcases exists_surjective_nat (Iio α) with ⟨e, he⟩
  let f : ℕ → OmegaOne := Nat.rec (Order.succ (e 0).val)
    (fun n prev => Order.succ (max prev (e (n + 1)).val))
  have hlt : ∀ n, f n < α := by
    intro n
    induction n with
    | zero => exact hα.2 (e 0).val (e 0).property
    | succ n ih => exact hα.2 _ (max_lt ih (e (n + 1)).property)
  have hsucc : ∀ n, IsSuccOrd (f n) := by
    intro n
    cases n with
    | zero => exact ⟨(e 0).val, rfl⟩
    | succ n => exact ⟨max (f n) (e (n + 1)).val, rfl⟩
  have hgt : ∀ n, f n < f (n + 1) := fun n =>
    (le_max_left _ _).trans_lt (Order.lt_succ _)
  refine ⟨f, strictMono_nat_of_lt_succ hgt, hsucc, hlt, fun β hβ => ?_⟩
  rcases he ⟨β, hβ⟩ with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hval : (e k).val = β := congrArg Subtype.val hk
  cases k with
  | zero => exact hval ▸ Order.lt_succ _
  | succ k => exact hval ▸ (le_max_right _ _).trans_lt (Order.lt_succ _)

private def ladder (α : OmegaOne) (hα : α ∈ statA) : ℕ → OmegaOne :=
  Classical.choose (exists_ladder (statA_subset_limOrd hα))

private lemma ladder_strictMono {α : OmegaOne} (hα : α ∈ statA) : StrictMono (ladder α hα) :=
  (Classical.choose_spec (exists_ladder (statA_subset_limOrd hα))).1

private lemma ladder_isSuccOrd {α : OmegaOne} (hα : α ∈ statA) (n : ℕ) :
    IsSuccOrd (ladder α hα n) :=
  (Classical.choose_spec (exists_ladder (statA_subset_limOrd hα))).2.1 n

private lemma ladder_lt {α : OmegaOne} (hα : α ∈ statA) (n : ℕ) : ladder α hα n < α :=
  (Classical.choose_spec (exists_ladder (statA_subset_limOrd hα))).2.2.1 n

private lemma ladder_cofinal {α : OmegaOne} (hα : α ∈ statA) {β : OmegaOne} (hβ : β < α) :
    ∃ n, β < ladder α hα n :=
  (Classical.choose_spec (exists_ladder (statA_subset_limOrd hα))).2.2.2 β hβ

/-- Underlying locally compact ladder-system space `Y_A = Succ(ω₁) ⊔ A`. -/
private structure YSpace : Type where
  val : OmegaOne
  prop : IsSuccOrd val ∨ val ∈ statA

private lemma YSpace.ext_iff {x y : YSpace} : x = y ↔ x.val = y.val := by
  cases x; cases y; simp only [mk.injEq]

private def yLim {α : OmegaOne} (hα : α ∈ statA) : YSpace :=
  ⟨α, Or.inr hα⟩

private def ladderY (α : OmegaOne) (hα : α ∈ statA) (n : ℕ) : YSpace :=
  ⟨ladder α hα n, Or.inl (ladder_isSuccOrd hα n)⟩

private instance : TopologicalSpace YSpace where
  IsOpen U := ∀ (α : OmegaOne) (hα : α ∈ statA), yLim hα ∈ U →
    ∃ N : ℕ, ∀ n ≥ N, ladderY α hα n ∈ U
  isOpen_univ _ _ _ := ⟨0, fun _ _ => mem_univ _⟩
  isOpen_inter U V hU hV α hα hmem := by
    rcases hU α hα hmem.1 with ⟨N₁, hN₁⟩
    rcases hV α hα hmem.2 with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun n hn => ⟨hN₁ n ((le_max_left _ _).trans hn),
      hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  isOpen_sUnion 𝒮 h𝒮 α hα hmem := by
    rcases mem_sUnion.mp hmem with ⟨U, hU𝒮, hUmem⟩
    rcases h𝒮 U hU𝒮 α hα hUmem with ⟨N, hN⟩
    exact ⟨N, fun n hn => mem_sUnion.mpr ⟨U, hU𝒮, hN n hn⟩⟩

private lemma isOpen_YSpace_iff {U : Set YSpace} :
    IsOpen U ↔ ∀ (α : OmegaOne) (hα : α ∈ statA), yLim hα ∈ U →
      ∃ N : ℕ, ∀ n ≥ N, ladderY α hα n ∈ U :=
  Iff.rfl

private def ladNbhd (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) : Set YSpace :=
  {yLim hα} ∪ {y : YSpace | ∃ n ≥ N, y = ladderY α hα n}

private lemma mem_ladNbhd_self (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) :
    yLim hα ∈ ladNbhd α hα N :=
  Or.inl rfl

private lemma ladNbhd_le {α : OmegaOne} {hα : α ∈ statA} {N : ℕ} {y : YSpace}
    (hy : y ∈ ladNbhd α hα N) : y.val ≤ α := by
  rcases hy with rfl | ⟨n, _, rfl⟩
  · exact le_rfl
  · exact le_of_lt (ladder_lt hα n)

private lemma isOpen_ladNbhd (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) :
    IsOpen (ladNbhd α hα N) := by
  rw [isOpen_YSpace_iff]
  intro β hβ hmem
  rcases hmem with h1 | ⟨n, _, h2⟩
  · have hβα : β = α := congrArg YSpace.val h1
    subst hβα
    exact ⟨N, fun n hn => Or.inr ⟨n, hn, rfl⟩⟩
  · have hsucc : IsSuccOrd β := by
      have : β = ladder α hα n := congrArg YSpace.val h2
      rw [this]; exact ladder_isSuccOrd hα n
    exact False.elim (not_isSuccOrd_of_isLimOrd (statA_subset_limOrd hβ) hsucc)

private lemma isClosed_ladNbhd (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) :
    IsClosed (ladNbhd α hα N) := by
  rw [← isOpen_compl_iff, isOpen_YSpace_iff]
  intro β hβ hmem
  have hβα : β ≠ α := fun heq => by
    subst heq; exact hmem (mem_ladNbhd_self β hβ N)
  rcases lt_or_gt_of_ne hβα with hlt | hgt
  · rcases ladder_cofinal hα hlt with ⟨M, hM⟩
    have hfin : {k : ℕ | ladder β hβ k ∈ ladder α hα '' Set.Iio M}.Finite := by
      refine Set.Finite.preimage (ladder_strictMono hβ).injective.injOn ?_
      exact (Set.finite_Iio M).image (ladder α hα)
    rcases hfin.bddAbove with ⟨K, hK⟩
    refine ⟨K + 1, fun n hn hbad => ?_⟩
    rcases hbad with h1 | ⟨m, _, h2⟩
    · have : ladder β hβ n = α := congrArg YSpace.val h1
      exact not_lt_of_ge (le_of_lt (ladder_lt hβ n)) (this ▸ hlt)
    · have hval : ladder β hβ n = ladder α hα m := congrArg YSpace.val h2
      have hmM : m < M := by
        by_contra hge
        push Not at hge
        have h1 : β < ladder α hα m := hM.trans_le ((ladder_strictMono hα).monotone hge)
        exact not_lt_of_ge (le_of_lt (ladder_lt hβ n)) (hval.symm ▸ h1)
      have hnK : n ≤ K := hK ⟨m, hmM, hval.symm⟩
      omega
  · rcases ladder_cofinal hβ hgt with ⟨M, hM⟩
    refine ⟨M, fun n hn hbad => ?_⟩
    have h1 : α < ladder β hβ n := hM.trans_le ((ladder_strictMono hβ).monotone hn)
    exact not_lt_of_ge (ladNbhd_le hbad) h1

private lemma isCompact_ladNbhd (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) :
    IsCompact (ladNbhd α hα N) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  rcases mem_iUnion.mp (hcov (mem_ladNbhd_self α hα N)) with ⟨i₀, hi₀⟩
  rcases (isOpen_YSpace_iff.mp (hU i₀)) α hα hi₀ with ⟨M, hM⟩
  have hpick : ∀ k : ℕ, k < M → ∃ i : ι, k ≥ N → ladderY α hα k ∈ U i := by
    intro k _
    by_cases hk : k ≥ N
    · rcases mem_iUnion.mp (hcov (Or.inr ⟨k, hk, rfl⟩)) with ⟨i, hi⟩
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => False.elim (hk h)⟩
  choose g hg using hpick
  let t : Finset ι := insert i₀ (Finset.univ.image fun k : Fin M => g k.val k.isLt)
  refine ⟨t, fun y hy => ?_⟩
  rcases hy with rfl | ⟨n, hnN, rfl⟩
  · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  · by_cases hnM : n < M
    · refine mem_iUnion₂.mpr ⟨g n hnM, Finset.mem_insert_of_mem ?_, hg n hnM hnN⟩
      exact Finset.mem_image.mpr ⟨⟨n, hnM⟩, Finset.mem_univ _, rfl⟩
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hM n (Nat.not_lt.mp hnM)⟩

private lemma countable_ladNbhd (α : OmegaOne) (hα : α ∈ statA) (N : ℕ) :
    (ladNbhd α hα N).Countable := by
  refine (countable_singleton (yLim hα)).union ?_
  refine (countable_range (ladderY α hα)).mono ?_
  rintro y ⟨n, _, rfl⟩
  exact ⟨n, rfl⟩

private lemma isOpen_singleton_succ {y : YSpace} (hy : IsSuccOrd y.val) :
    IsOpen ({y} : Set YSpace) := by
  rw [isOpen_YSpace_iff]
  intro α hα hmem
  have hval : α = y.val := congrArg YSpace.val hmem
  exact False.elim (not_isSuccOrd_of_isLimOrd (statA_subset_limOrd hα) (hval ▸ hy))

private lemma isClosed_singleton_YSpace (y : YSpace) :
    IsClosed ({y} : Set YSpace) := by
  rw [← isOpen_compl_iff, isOpen_YSpace_iff]
  intro α hα _
  by_cases hex : ∃ k, ladder α hα k = y.val
  · rcases hex with ⟨k, hk⟩
    refine ⟨k + 1, fun n hn hbad => ?_⟩
    have hval : ladder α hα n = y.val := congrArg YSpace.val hbad
    have hnk : n = k := (ladder_strictMono hα).injective (hval.trans hk.symm)
    omega
  · push Not at hex
    exact ⟨0, fun n _ hbad => hex n (congrArg YSpace.val hbad)⟩

private instance : T2Space YSpace where
  t2 x y hne := by
    rcases x.prop with hx | hx
    · exact ⟨{x}, {x}ᶜ, isOpen_singleton_succ hx, (isClosed_singleton_YSpace x).isOpen_compl,
        rfl, fun h => hne (mem_singleton_iff.mp h).symm, disjoint_compl_right⟩
    · rcases y.prop with hy | hy
      · exact ⟨{y}ᶜ, {y}, (isClosed_singleton_YSpace y).isOpen_compl, isOpen_singleton_succ hy,
          fun h => hne (mem_singleton_iff.mp h), rfl, disjoint_compl_left⟩
      · have hneval : x.val ≠ y.val := fun h => hne (YSpace.ext_iff.mpr h)
        have hx' : x = yLim hx := YSpace.ext_iff.mpr rfl
        have hynot : y ∉ ladNbhd x.val hx 0 := by
          intro hbad
          rcases hbad with h1 | ⟨n, _, h2⟩
          · exact hneval (congrArg YSpace.val h1).symm
          · exact not_isSuccOrd_of_isLimOrd (statA_subset_limOrd hy)
              ((congrArg YSpace.val h2) ▸ ladder_isSuccOrd hx n)
        exact ⟨ladNbhd x.val hx 0, (ladNbhd x.val hx 0)ᶜ,
          isOpen_ladNbhd x.val hx 0, (isClosed_ladNbhd x.val hx 0).isOpen_compl,
          Or.inl hx', hynot, disjoint_compl_right⟩

open Classical in
private def yBasis (x : YSpace) (N : ℕ) : Set YSpace :=
  if hx : x.val ∈ statA then ladNbhd x.val hx N else {x}

private lemma mem_yBasis (x : YSpace) (N : ℕ) : x ∈ yBasis x N := by
  unfold yBasis
  split_ifs with hx
  · exact Or.inl (YSpace.ext_iff.mpr rfl)
  · rfl

private lemma isOpen_yBasis (x : YSpace) (N : ℕ) : IsOpen (yBasis x N) := by
  unfold yBasis
  split_ifs with hx
  · exact isOpen_ladNbhd x.val hx N
  · exact isOpen_singleton_succ (x.prop.resolve_right hx)

private lemma isCompact_yBasis (x : YSpace) (N : ℕ) : IsCompact (yBasis x N) := by
  unfold yBasis
  split_ifs with hx
  · exact isCompact_ladNbhd x.val hx N
  · exact isCompact_singleton

private lemma yBasis_hasBasis (x : YSpace) :
    (𝓝 x).HasBasis (fun _ : ℕ => True) (yBasis x) := by
  rw [hasBasis_iff]
  intro s
  constructor
  · intro hs
    rcases mem_nhds_iff.mp hs with ⟨U, hUs, hUopen, hxU⟩
    by_cases hx : x.val ∈ statA
    · have hx' : yLim hx ∈ U := by
        have heq : yLim hx = x := YSpace.ext_iff.mpr rfl
        rw [heq]
        exact hxU
      rcases (isOpen_YSpace_iff.mp hUopen) x.val hx hx' with ⟨N, hN⟩
      refine ⟨N, trivial, fun y hy => hUs ?_⟩
      simp only [yBasis, hx, ↓reduceDIte] at hy
      rcases hy with rfl | ⟨n, hn, rfl⟩
      · exact hx'
      · exact hN n hn
    · refine ⟨0, trivial, fun y hy => hUs ?_⟩
      simp only [yBasis, hx, ↓reduceDIte] at hy
      rw [mem_singleton_iff.mp hy]
      exact hxU
  · rintro ⟨N, _, hsub⟩
    exact Filter.mem_of_superset ((isOpen_yBasis x N).mem_nhds (mem_yBasis x N)) hsub

private instance : LocallyCompactSpace YSpace :=
  LocallyCompactSpace.of_hasBasis yBasis_hasBasis (fun x N _ => isCompact_yBasis x N)

private lemma isCompact_YSpace_cover {K : Set YSpace} (hK : IsCompact K) :
    ∃ t : Finset YSpace, K ⊆ ⋃ y ∈ t, yBasis y 0 := by
  refine hK.elim_finite_subcover (fun y : YSpace => yBasis y 0) (fun y => isOpen_yBasis y 0) ?_
  intro y _
  exact mem_iUnion.mpr ⟨y, mem_yBasis y 0⟩

private lemma isCompact_YSpace_finite_statA {K : Set YSpace} (hK : IsCompact K) :
    {y : YSpace | y ∈ K ∧ y.val ∈ statA}.Finite := by
  rcases isCompact_YSpace_cover hK with ⟨t, ht⟩
  refine t.finite_toSet.subset ?_
  rintro y ⟨hyK, hyA⟩
  rcases mem_iUnion₂.mp (ht hyK) with ⟨z, hzt, hyz⟩
  have hyz_eq : y = z := by
    unfold yBasis at hyz
    split_ifs at hyz with hz
    · rcases hyz with h1 | ⟨n, _, h2⟩
      · exact h1.trans (YSpace.ext_iff.mpr rfl)
      · exact False.elim (not_isSuccOrd_of_isLimOrd (statA_subset_limOrd hyA)
          ((congrArg YSpace.val h2) ▸ ladder_isSuccOrd hz n))
    · exact mem_singleton_iff.mp hyz
  exact hyz_eq ▸ hzt

private lemma isCompact_YSpace_bddAbove {K : Set YSpace} (hK : IsCompact K) :
    ∃ δ : OmegaOne, ∀ y ∈ K, y.val < δ := by
  rcases isCompact_YSpace_cover hK with ⟨t, ht⟩
  have hcnt : K.Countable := by
    refine (t.countable_toSet.biUnion fun y _ => ?_).mono ht
    unfold yBasis
    split_ifs with hy
    · exact countable_ladNbhd y.val hy 0
    · exact countable_singleton y
  rcases OmegaOne.bddAbove_of_countable (hcnt.image YSpace.val) with ⟨M, hM⟩
  exact ⟨Order.succ M, fun y hy => (hM ⟨y, hy, rfl⟩).trans_lt (Order.lt_succ M)⟩

/-- Sokolov's compactum `K_A = OnePoint Y_A`. -/
private abbrev KSpace : Type := OnePoint YSpace

private lemma onePoint_cases (z : KSpace) :
    z = OnePoint.infty ∨ ∃ y : YSpace, z = OnePoint.some y := by
  induction z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe y => exact Or.inr ⟨y, rfl⟩

private lemma mem_closure_infty_iff {T : Set YSpace} :
    (OnePoint.infty : KSpace) ∈ closure (OnePoint.some '' T) ↔
      ∀ K : Set YSpace, IsCompact K → ¬ T ⊆ K := by
  rw [mem_closure_iff]
  constructor
  · intro h K hK hsub
    have hopen : IsOpen ((OnePoint.some '' K)ᶜ : Set KSpace) :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩
    have hinf : (OnePoint.infty : KSpace) ∈ (OnePoint.some '' K)ᶜ := by
      rintro ⟨y, _, hy⟩; cases hy
    rcases h _ hopen hinf with ⟨z, hz1, y, hyT, rfl⟩
    exact hz1 ⟨y, hsub hyT, rfl⟩
  · intro h U hU hinf
    have hK := (OnePoint.isOpen_iff_of_mem hinf).mp hU
    have hnot : ¬ T ⊆ (OnePoint.some ⁻¹' U)ᶜ := h _ hK.2
    rw [not_subset] at hnot
    rcases hnot with ⟨y, hyT, hyU⟩
    rw [mem_compl_iff, not_not] at hyU
    exact ⟨OnePoint.some y, hyU, y, hyT, rfl⟩

/-! ### 3. Proof of `¬ CorsonCompactSpace KSpace` -/

private lemma not_corsonCompactSpace_KSpace : ¬ CorsonCompactSpace KSpace := by
  classical
  intro hCorson
  rcases hCorson.out with ⟨_, _, Γ, e, he, hsupp⟩
  let e' : KSpace → (Γ → ℝ) := fun x γ => e x γ - e OnePoint.infty γ
  have he'_cont : Continuous e' :=
    continuous_pi fun γ => ((continuous_apply γ).comp he.continuous).sub continuous_const
  have he'_inj : Function.Injective e' := by
    intro x y hxy
    apply he.injective
    funext γ
    have hγ := congrFun hxy γ
    dsimp only [e'] at hγ
    linarith
  have he'_inf : ∀ γ, e' OnePoint.infty γ = 0 := fun γ => sub_self _
  have he'_supp : ∀ x : KSpace, {γ : Γ | e' x γ ≠ 0}.Countable := by
    intro x
    refine ((hsupp x).union (hsupp OnePoint.infty)).mono ?_
    intro γ hγ
    by_contra hboth
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hboth
    have : e' x γ = 0 := by simp only [hboth.1, hboth.2, sub_self, e']
    exact hγ this
  have hpick : ∀ (α : OmegaOne) (hα : α ∈ statA),
      ∃ (γ : Γ) (N : ℕ), e' (OnePoint.some (yLim hα)) γ ≠ 0 ∧
        e' (OnePoint.some (ladderY α hα N)) γ ≠ 0 := by
    intro α hα
    have hne : e' (OnePoint.some (yLim hα)) ≠ e' OnePoint.infty := fun h => by
      have := he'_inj h; cases this
    have hexγ : ∃ γ : Γ, e' (OnePoint.some (yLim hα)) γ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext γ
      rw [hall γ, he'_inf γ]
    rcases hexγ with ⟨γ, hγ⟩
    have hopen : IsOpen {y : YSpace | e' (OnePoint.some y) γ ≠ 0} := by
      have hcont : Continuous (fun y : YSpace => e' (OnePoint.some y) γ) :=
        (continuous_apply γ).comp (he'_cont.comp OnePoint.continuous_coe)
      exact isOpen_ne.preimage hcont
    rcases (isOpen_YSpace_iff.mp hopen) α hα hγ with ⟨N, hN⟩
    exact ⟨γ, N, hγ, hN N le_rfl⟩
  let γChoice : ∀ (α : OmegaOne) (hα : α ∈ statA), Γ := fun α hα =>
    Classical.choose (hpick α hα)
  let NChoice : ∀ (α : OmegaOne) (hα : α ∈ statA), ℕ := fun α hα =>
    Classical.choose (Classical.choose_spec (hpick α hα))
  have hγ_ne : ∀ (α : OmegaOne) (hα : α ∈ statA),
      e' (OnePoint.some (yLim hα)) (γChoice α hα) ≠ 0 := fun α hα =>
    (Classical.choose_spec (Classical.choose_spec (hpick α hα))).1
  have hN_ne : ∀ (α : OmegaOne) (hα : α ∈ statA),
      e' (OnePoint.some (ladderY α hα (NChoice α hα))) (γChoice α hα) ≠ 0 := fun α hα =>
    (Classical.choose_spec (Classical.choose_spec (hpick α hα))).2
  let g : OmegaOne → OmegaOne := fun α =>
    if hα : α ∈ statA then ladder α hα (NChoice α hα) else ⊥
  have hreg : ∀ α ∈ statA, g α < α := by
    intro α hα
    simp only [g, hα, ↓reduceDIte]
    exact ladder_lt hα (NChoice α hα)
  rcases fodor_lemma isStationary_statA hreg with ⟨βstar, hS1⟩
  let S1 : Set OmegaOne := {α ∈ statA | g α = βstar}
  have hS1_unc : ¬ S1.Countable := stationary_uncountable hS1
  have hS1_ne : S1.Nonempty := by
    by_contra hempty
    exact hS1_unc ((Set.not_nonempty_iff_eq_empty.mp hempty) ▸ countable_empty)
  rcases hS1_ne with ⟨α₀, hα₀A, hα₀eq⟩
  have hβstar_succ : IsSuccOrd βstar := by
    have : ladder α₀ hα₀A (NChoice α₀ hα₀A) = βstar := by
      simpa only [g, hα₀A, ↓reduceDIte] using hα₀eq
    rw [← this]
    exact ladder_isSuccOrd hα₀A (NChoice α₀ hα₀A)
  let ystar : KSpace := OnePoint.some ⟨βstar, Or.inl hβstar_succ⟩
  let suppStar : Set Γ := {γ : Γ | e' ystar γ ≠ 0}
  have hsuppStar_cnt : suppStar.Countable := he'_supp ystar
  have hS1_sub : S1 ⊆ ⋃ p : suppStar × ℕ,
      {α : OmegaOne | ∃ hα : α ∈ statA, α ∈ S1 ∧ γChoice α hα = p.1.val ∧
        (1 : ℝ) / ((p.2 : ℝ) + 1) < |e' (OnePoint.some (yLim hα)) p.1.val|} := by
    intro α hαS1
    have hαA : α ∈ statA := hαS1.1
    have hladeq : ladder α hαA (NChoice α hαA) = βstar := by
      simpa only [g, hαA, ↓reduceDIte] using hαS1.2
    have hys : OnePoint.some (ladderY α hαA (NChoice α hαA)) = ystar := by
      congr 1
      exact YSpace.ext_iff.mpr hladeq
    have hγmem : γChoice α hαA ∈ suppStar := by
      change e' ystar (γChoice α hαA) ≠ 0
      rw [← hys]
      exact hN_ne α hαA
    have hpos : 0 < |e' (OnePoint.some (yLim hαA)) (γChoice α hαA)| :=
      abs_pos.mpr (hγ_ne α hαA)
    rcases exists_nat_one_div_lt hpos with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨(⟨γChoice α hαA, hγmem⟩, k), hαA, hαS1, rfl, hk⟩
  have hcnt_idx : Countable (suppStar × ℕ) := by
    have : Countable suppStar := hsuppStar_cnt.to_subtype
    infer_instance
  have hex_p : ∃ p : suppStar × ℕ,
      ¬ ({α : OmegaOne | ∃ hα : α ∈ statA, α ∈ S1 ∧ γChoice α hα = p.1.val ∧
        (1 : ℝ) / ((p.2 : ℝ) + 1) < |e' (OnePoint.some (yLim hα)) p.1.val|}).Countable := by
    by_contra hall
    push Not at hall
    exact hS1_unc ((countable_iUnion hall).mono hS1_sub)
  rcases hex_p with ⟨⟨⟨γstar, _⟩, kstar⟩, hS2_unc⟩
  let S2 : Set OmegaOne := {α : OmegaOne | ∃ hα : α ∈ statA, α ∈ S1 ∧ γChoice α hα = γstar ∧
    (1 : ℝ) / ((kstar : ℝ) + 1) < |e' (OnePoint.some (yLim hα)) γstar|}
  let T : Set YSpace := {y : YSpace | y.val ∈ S2}
  have hT_inf : T.Infinite := by
    intro hfin
    apply hS2_unc
    change S2.Countable
    have himg : S2 = YSpace.val '' T := by
      ext α
      constructor
      · intro hα
        exact ⟨yLim hα.1, hα, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [himg]
    exact (hfin.image YSpace.val).countable
  have hinf_clos : (OnePoint.infty : KSpace) ∈ closure (OnePoint.some '' T) := by
    rw [mem_closure_infty_iff]
    intro K hK hsub
    have hT_sub : T ⊆ {y : YSpace | y ∈ K ∧ y.val ∈ statA} := fun y hy => ⟨hsub hy, hy.1⟩
    exact hT_inf ((isCompact_YSpace_finite_statA hK).subset hT_sub)
  have hopen_nbhd : IsOpen {x : KSpace | |e' x γstar| < (1 : ℝ) / ((kstar : ℝ) + 1)} := by
    have hcont : Continuous (fun x : KSpace => |e' x γstar|) :=
      continuous_abs.comp ((continuous_apply γstar).comp he'_cont)
    exact isOpen_Iio.preimage hcont
  have hinf_in : (OnePoint.infty : KSpace) ∈
      {x : KSpace | |e' x γstar| < (1 : ℝ) / ((kstar : ℝ) + 1)} := by
    simp only [mem_ofPred_eq, he'_inf, abs_zero]
    positivity
  rcases (mem_closure_iff.mp hinf_clos) _ hopen_nbhd hinf_in with ⟨_, hlt, y, hyT, rfl⟩
  rcases hyT with ⟨hαA, _, _, hgt⟩
  have hy_eq : y = yLim hαA := YSpace.ext_iff.mpr rfl
  rw [hy_eq] at hlt
  exact not_lt_of_ge (le_of_lt hgt) hlt

/-! ### 4. Sokolov's class `InSokolovClass` and preservation under `CpSpace` -/

private lemma hasCountableNetwork_of_continuous_surj {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) (hX : CountableNetwork X) :
    CountableNetwork Y := by
  rcases hX.out with ⟨𝒩, h𝒩_cnt, h𝒩⟩
  refine ⟨(fun B => f '' B) '' 𝒩, h𝒩_cnt.image _, fun y U hU hy => ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  rcases h𝒩 x (f ⁻¹' U) (hU.preimage hf) hy with ⟨B, hB𝒩, hxB, hBU⟩
  exact ⟨f '' B, ⟨B, hB𝒩, rfl⟩, ⟨x, hxB, rfl⟩, image_subset_iff.mpr hBU⟩

private lemma hasCountableNetwork_pi_fin {X : Type} [TopologicalSpace X]
    (hX : CountableNetwork X) (m : ℕ) : CountableNetwork (Fin m → X) := by
  rcases hX.out with ⟨𝒩, h𝒩_cnt, h𝒩⟩
  have : Countable 𝒩 := h𝒩_cnt.to_subtype
  let mkSet : (Fin m → 𝒩) → Set (Fin m → X) := fun B => {x | ∀ i, x i ∈ (B i).val}
  refine ⟨range mkSet, countable_range mkSet, fun x U hU hx => ?_⟩
  rcases isOpen_pi_iff.mp hU x hx with ⟨I, t, ht, hsub⟩
  have hpick : ∀ i : Fin m, ∃ B : 𝒩, x i ∈ B.val ∧ (i ∈ I → B.val ⊆ t i) := by
    intro i
    by_cases hi : i ∈ I
    · rcases h𝒩 (x i) (t i) (ht i hi).1 (ht i hi).2 with ⟨B, hB𝒩, hxiB, hBV⟩
      exact ⟨⟨B, hB𝒩⟩, hxiB, fun _ => hBV⟩
    · rcases h𝒩 (x i) univ isOpen_univ trivial with ⟨B, hB𝒩, hxiB, _⟩
      exact ⟨⟨B, hB𝒩⟩, hxiB, fun h => False.elim (hi h)⟩
  choose B hB1 hB2 using hpick
  refine ⟨mkSet B, ⟨B, rfl⟩, hB1, fun y hy => hsub ?_⟩
  intro i hi
  exact hB2 i hi (hy i)

private lemma hasCountableNetwork_cpSpace {X : Type} [TopologicalSpace X]
    (hX : CountableNetwork X) : CountableNetwork (CpSpace X) :=
  (CountableNetwork.invariant PointwiseFunctionSpace.homeomorphSubtype).mp
    (PointwiseFunctionSpace.countableNetwork hX inferInstance)

private lemma isLindelof_of_hasCountableNetwork {X : Type} [TopologicalSpace X]
    (hX : CountableNetwork X) : LindelofSpace X := by
  have : HereditarilyLindelofSpace X := CountableNetwork.hereditarilyLindelof
  infer_instance

private lemma lindelofSpace_of_continuous_surj {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) [LindelofSpace X] :
    LindelofSpace Y := by
  refine ⟨isLindelof_iff_countable_subcover.mpr ?_⟩
  intro ι U hU hcov
  have hcovX : (univ : Set X) ⊆ ⋃ i, f ⁻¹' U i := fun x _ => by
    rcases mem_iUnion.mp (hcov (mem_univ (f x))) with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
  rcases isLindelof_iff_countable_subcover.mp (isLindelof_univ (X := X))
    (fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf) hcovX with ⟨s, hscnt, hscov⟩
  refine ⟨s, hscnt, fun y _ => ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  rcases mem_iUnion₂.mp (hscov (mem_univ x)) with ⟨i, his, hxi⟩
  exact mem_iUnion₂.mpr ⟨i, his, hxi⟩

private def HasCountableTightness (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (x : X), x ∈ closure A → ∃ C : Set X, C ⊆ A ∧ C.Countable ∧ x ∈ closure C

private lemma hasCountableTightness_of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : HasCountableTightness X) :
    HasCountableTightness Y := by
  intro A y hy
  have hx : e.symm y ∈ closure (e ⁻¹' A) := by
    have : e.symm '' closure A = closure (e.symm '' A) := e.symm.image_closure A
    have hmem : e.symm y ∈ closure (e.symm '' A) := this ▸ ⟨y, hy, rfl⟩
    have heq : e.symm '' A = e ⁻¹' A := by
      ext z
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa only [Homeomorph.apply_symm_apply] using hw
      · intro hz; exact ⟨e z, hz, e.symm_apply_apply z⟩
    exact heq ▸ hmem
  rcases hX (e ⁻¹' A) (e.symm y) hx with ⟨C, hCA, hCcnt, hxC⟩
  refine ⟨e '' C, image_subset_iff.mpr hCA, hCcnt.image e, ?_⟩
  have hmem : e (e.symm y) ∈ e '' closure C := ⟨e.symm y, hxC, rfl⟩
  rw [e.apply_symm_apply, e.image_closure] at hmem
  exact hmem

/-- Sokolov's class of spaces preserved under `CpSpace`. -/
private structure InSokolovClass (X : Type) [TopologicalSpace X] : Prop where
  lindelof_pow : ∀ m : ℕ, LindelofSpace (Fin m → X)
  tight_pow : ∀ m : ℕ, HasCountableTightness (Fin m → X)
  exists_retraction : ∀ (d : ℕ → ℕ) (F : ∀ n : ℕ, Set (Fin (d n) → X)),
    (∀ n, IsClosed (F n)) →
    ∃ r : X → X, Continuous r ∧ (∀ x, r (r x) = r x) ∧
      CountableNetwork (range r) ∧
      ∀ n, ∀ x ∈ F n, (r ∘ x) ∈ F n

private lemma lindelofSpace_of_inSokolovClass {X : Type} [TopologicalSpace X]
    (hX : InSokolovClass X) : LindelofSpace X := by
  have : LindelofSpace (Fin 1 → X) := hX.lindelof_pow 1
  exact lindelofSpace_of_continuous_surj (Homeomorph.funUnique (Fin 1) X).continuous
    (Homeomorph.funUnique (Fin 1) X).surjective

private lemma inSokolovClass_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : InSokolovClass X) : InSokolovClass Y where
  lindelof_pow m := by
    have : LindelofSpace (Fin m → X) := hX.lindelof_pow m
    let em : (Fin m → X) ≃ₜ (Fin m → Y) := Homeomorph.piCongrRight fun _ => e
    exact lindelofSpace_of_continuous_surj em.continuous em.surjective
  tight_pow m := by
    let em : (Fin m → X) ≃ₜ (Fin m → Y) := Homeomorph.piCongrRight fun _ => e
    exact hasCountableTightness_of_homeomorph em (hX.tight_pow m)
  exists_retraction d F hF := by
    let F' : ∀ n : ℕ, Set (Fin (d n) → X) := fun n => (fun x => e ∘ x) ⁻¹' F n
    have hF' : ∀ n, IsClosed (F' n) := fun n =>
      (hF n).preimage (continuous_pi fun i => e.continuous.comp (continuous_apply i))
    rcases hX.exists_retraction d F' hF' with ⟨r, hr_cont, hr_idem, hr_net, hr_pres⟩
    let r' : Y → Y := fun y => e (r (e.symm y))
    have hr'_cont : Continuous r' := e.continuous.comp (hr_cont.comp e.symm.continuous)
    have hr'_idem : ∀ y, r' (r' y) = r' y := fun y => by
      simp only [r', e.symm_apply_apply, hr_idem]
    have hr'_net : CountableNetwork (range r') := by
      let φ : range r → range r' := fun z =>
        ⟨e z.val, by
          rcases z.property with ⟨x, hx⟩
          exact ⟨e x, by simp only [r', e.symm_apply_apply, hx]⟩⟩
      have hφ_cont : Continuous φ :=
        (e.continuous.comp continuous_subtypeVal).subtype_mk _
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨_, y, rfl⟩
        exact ⟨⟨r (e.symm y), ⟨e.symm y, rfl⟩⟩, rfl⟩
      exact hasCountableNetwork_of_continuous_surj hφ_cont hφ_surj hr_net
    refine ⟨r', hr'_cont, hr'_idem, hr'_net, fun n y hy => ?_⟩
    have hy' : e.symm ∘ y ∈ F' n := by
      change e ∘ (e.symm ∘ y) ∈ F n
      have heq : e ∘ (e.symm ∘ y) = y := funext fun i => e.apply_symm_apply (y i)
      rw [heq]
      exact hy
    exact hr_pres n (e.symm ∘ y) hy'

/-- Basic rational box in `Fin m → CpSpace X`. -/
private def cpBox {X : Type} [TopologicalSpace X] {m d : ℕ}
    (x : Fin d → X) (I : Fin m → Fin d → ℚ × ℚ) : Set (Fin m → CpSpace X) :=
  {f | ∀ (j : Fin m) (l : Fin d), (f j).val (x l) ∈ Ioo ((I j l).1 : ℝ) ((I j l).2 : ℝ)}

private lemma isOpen_cpBox {X : Type} [TopologicalSpace X] {m d : ℕ}
    (x : Fin d → X) (I : Fin m → Fin d → ℚ × ℚ) : IsOpen (cpBox x I) := by
  have heq : cpBox x I = ⋂ j : Fin m, ⋂ l : Fin d,
      (fun f : Fin m → CpSpace X => (f j).val (x l)) ⁻¹' Ioo ((I j l).1 : ℝ) ((I j l).2 : ℝ) := by
    ext f; simp only [cpBox, mem_Ioo, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [heq]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun l => ?_
  have hcont : Continuous (fun f : Fin m → CpSpace X => (f j).val (x l)) :=
    (continuous_apply (x l)).comp (continuous_subtypeVal.comp (continuous_apply j))
  exact isOpen_Ioo.preimage hcont

private lemma exists_cpBox_subset {X : Type} [TopologicalSpace X] {m : ℕ}
    {U : Set (Fin m → CpSpace X)} (hU : IsOpen U) {f : Fin m → CpSpace X} (hf : f ∈ U) :
    ∃ (d : ℕ) (x : Fin d → X) (I : Fin m → Fin d → ℚ × ℚ), f ∈ cpBox x I ∧ cpBox x I ⊆ U := by
  classical
  rcases isOpen_pi_iff.mp hU f hf with ⟨J, t, ht, hsub⟩
  have hcoord : ∀ j : Fin m, ∃ (S : Finset X) (ε : ℝ), 0 < ε ∧
      ∀ g : CpSpace X, (∀ x ∈ S, |g.val x - (f j).val x| < ε) → (j ∈ J → g ∈ t j) := by
    intro j
    by_cases hj : j ∈ J
    · rcases isOpen_induced_iff.mp (ht j hj).1 with ⟨W, hWopen, hWt⟩
      have hfjW : (f j).val ∈ W := by
        have h := (ht j hj).2
        rw [← hWt] at h
        exact h
      rcases isOpen_pi_iff.mp hWopen (f j).val hfjW with ⟨S, u, hu, hKsub⟩
      have hKball : ∀ x ∈ S, ∃ ε : ℝ, 0 < ε ∧ Metric.ball ((f j).val x) ε ⊆ u x := fun x hx =>
        Metric.isOpen_iff.mp (hu x hx).1 ((f j).val x) (hu x hx).2
      by_cases hSne : S.Nonempty
      · let εf : X → ℝ := fun x => if hx : x ∈ S then Classical.choose (hKball x hx) else 1
        let ε : ℝ := S.inf' hSne εf
        have hε_pos : 0 < ε := by
          rw [Finset.lt_inf'_iff]
          intro x hxS
          simp only [εf, hxS, ↓reduceDIte]
          exact (Classical.choose_spec (hKball x hxS)).1
        refine ⟨S, ε, hε_pos, fun g hg _ => ?_⟩
        rw [← hWt]
        apply hKsub
        intro x hxS
        have hxS' : x ∈ S := Finset.mem_coe.mp hxS
        have hle : ε ≤ εf x := Finset.inf'_le εf hxS'
        have hspec := Classical.choose_spec (hKball x hxS')
        apply hspec.2
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : |g.val x - (f j).val x| < ε := hg x hxS'
        have h2 : εf x = Classical.choose (hKball x hxS') := by simp only [εf, hxS', ↓reduceDIte]
        linarith
      · refine ⟨∅, 1, zero_lt_one, fun g _ _ => ?_⟩
        rw [← hWt]
        apply hKsub
        intro x hxS
        exact False.elim (hSne ⟨x, Finset.mem_coe.mp hxS⟩)
    · exact ⟨∅, 1, zero_lt_one, fun _ _ h => False.elim (hj h)⟩
  choose S ε hε hS using hcoord
  let Sall : Finset X := Finset.univ.biUnion S
  let d : ℕ := Sall.card
  let x : Fin d → X := fun l => (Sall.equivFin.symm l).val
  have hI : ∀ (j : Fin m) (l : Fin d), ∃ q : ℚ × ℚ,
      (f j).val (x l) ∈ Ioo (q.1 : ℝ) (q.2 : ℝ) ∧
        ∀ r ∈ Ioo (q.1 : ℝ) (q.2 : ℝ), |r - (f j).val (x l)| < ε j := by
    intro j l
    rcases exists_rat_btwn (sub_lt_self ((f j).val (x l)) (hε j)) with ⟨q₁, hq₁_lo, hq₁_hi⟩
    rcases exists_rat_btwn (lt_add_of_pos_right ((f j).val (x l)) (hε j)) with ⟨q₂, hq₂_lo, hq₂_hi⟩
    refine ⟨(q₁, q₂), ⟨hq₁_hi, hq₂_lo⟩, fun r ⟨hr1, hr2⟩ => ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  choose I hI_mem hI_lt using hI
  refine ⟨d, x, I, hI_mem, fun g hg => hsub fun j hj => ?_⟩
  refine hS j (g j) (fun y hyS => ?_) hj
  have hyAll : y ∈ Sall := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hyS⟩
  let l : Fin d := Sall.equivFin ⟨y, hyAll⟩
  have hxl : x l = y := by
    dsimp only [x, l]
    simp only [Equiv.symm_apply_apply]
  rw [← hxl]
  exact hI_lt j l _ (hg j l)

private def dualRetract {X : Type} [TopologicalSpace X] (r : X → X) (hr : Continuous r) :
    CpSpace X → CpSpace X :=
  fun f => ⟨f.val ∘ r, f.property.comp hr⟩

private lemma continuous_dualRetract {X : Type} [TopologicalSpace X] (r : X → X)
    (hr : Continuous r) : Continuous (dualRetract r hr) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun x => (continuous_apply (r x)).comp continuous_subtypeVal

private lemma dualRetract_idem {X : Type} [TopologicalSpace X] {r : X → X}
    (hr : Continuous r) (hidem : ∀ x, r (r x) = r x) (f : CpSpace X) :
    dualRetract r hr (dualRetract r hr f) = dualRetract r hr f :=
  Subtype.ext (funext fun x => congrArg f.val (hidem x))

private lemma hasCountableNetwork_range_dualRetract {X : Type} [TopologicalSpace X]
    {r : X → X} (hr : Continuous r) (hidem : ∀ x, r (r x) = r x)
    (hnet : CountableNetwork (range r)) :
    CountableNetwork (range (dualRetract r hr)) := by
  have hcp_net : CountableNetwork (CpSpace (range r)) := hasCountableNetwork_cpSpace hnet
  let Φ : CpSpace (range r) → range (dualRetract r hr) := fun g =>
    ⟨⟨fun x => g.val ⟨r x, ⟨x, rfl⟩⟩, g.property.comp (hr.subtype_mk _)⟩, by
      refine ⟨⟨fun x => g.val ⟨r x, ⟨x, rfl⟩⟩, g.property.comp (hr.subtype_mk _)⟩, ?_⟩
      apply Subtype.ext
      funext x
      change g.val ⟨r (r x), _⟩ = g.val ⟨r x, _⟩
      exact congrArg g.val (Subtype.ext (hidem x))⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun x =>
      (continuous_apply (⟨r x, ⟨x, rfl⟩⟩ : range r)).comp continuous_subtypeVal
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨_, f, rfl⟩
    refine ⟨⟨fun y => f.val y.val, f.property.comp continuous_subtypeVal⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl
  exact hasCountableNetwork_of_continuous_surj hΦ_cont hΦ_surj hcp_net

/-- Arhangel'skii–Pytkeev countable tightness for finite powers of `CpSpace X`. -/
private lemma hasCountableTightness_pi_fin_cpSpace {X : Type} [TopologicalSpace X]
    (hX : InSokolovClass X) (m : ℕ) : HasCountableTightness (Fin m → CpSpace X) := by
  intro A f hf
  let U : ∀ (k n : ℕ), A → Set (Fin k → X) := fun k n g =>
    {x : Fin k → X | ∀ (j : Fin k) (i : Fin m),
      |(g.val i).val (x j) - (f i).val (x j)| < (1 : ℝ) / ((n : ℝ) + 1)}
  have hU_open : ∀ k n (g : A), IsOpen (U k n g) := by
    intro k n g
    have heq : U k n g = ⋂ j : Fin k, ⋂ i : Fin m,
        (fun x : Fin k → X => |(g.val i).val (x j) - (f i).val (x j)|) ⁻¹'
          Iio ((1 : ℝ) / ((n : ℝ) + 1)) := by
      ext x; simp only [one_div, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iio, U]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous (fun x : Fin k → X => |(g.val i).val (x j) - (f i).val (x j)|) :=
      continuous_abs.comp (((g.val i).property.comp (continuous_apply j)).sub
        ((f i).property.comp (continuous_apply j)))
    exact isOpen_Iio.preimage hcont
  have hU_cov : ∀ k n, (univ : Set (Fin k → X)) ⊆ ⋃ g : A, U k n g := by
    intro k n x _
    let W : Set (Fin m → CpSpace X) :=
      {g | ∀ (j : Fin k) (i : Fin m),
        |(g i).val (x j) - (f i).val (x j)| < (1 : ℝ) / ((n : ℝ) + 1)}
    have hW_open : IsOpen W := by
      have heq : W = ⋂ j : Fin k, ⋂ i : Fin m,
          (fun g : Fin m → CpSpace X => |(g i).val (x j) - (f i).val (x j)|) ⁻¹'
            Iio ((1 : ℝ) / ((n : ℝ) + 1)) := by
        ext g; simp only [one_div, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iio, W]
      rw [heq]
      refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
      have h1 : Continuous (fun g : Fin m → CpSpace X => (g i).val (x j)) :=
        (continuous_apply (x j)).comp (continuous_subtypeVal.comp (continuous_apply i))
      have hcont : Continuous
          (fun g : Fin m → CpSpace X => |(g i).val (x j) - (f i).val (x j)|) :=
        continuous_abs.comp (h1.sub continuous_const)
      exact isOpen_Iio.preimage hcont
    have hfW : f ∈ W := fun j i => by
      simp only [sub_self, abs_zero]
      positivity
    rcases (mem_closure_iff.mp hf) W hW_open hfW with ⟨g, hgW, hgA⟩
    exact mem_iUnion.mpr ⟨⟨g, hgA⟩, hgW⟩
  have hsub : ∀ k n, ∃ s : Set A, s.Countable ∧ (univ : Set (Fin k → X)) ⊆ ⋃ g ∈ s, U k n g := by
    intro k n
    have : LindelofSpace (Fin k → X) := hX.lindelof_pow k
    exact isLindelof_iff_countable_subcover.mp isLindelof_univ (U k n) (hU_open k n) (hU_cov k n)
  choose s hscnt hscov using hsub
  let C : Set (Fin m → CpSpace X) := ⋃ k : ℕ, ⋃ n : ℕ, Subtype.val '' s k n
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro g hg
    rcases mem_iUnion.mp hg with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨n, g', _, rfl⟩
    exact g'.property
  · exact countable_iUnion fun k => countable_iUnion fun n => (hscnt k n).image Subtype.val
  · rw [mem_closure_iff]
    intro V hV hfV
    rcases exists_cpBox_subset hV hfV with ⟨k, x, I, hfBox, hBoxV⟩
    have hpos : ∀ (i : Fin m) (j : Fin k),
        0 < min ((f i).val (x j) - (I i j).1) ((I i j).2 - (f i).val (x j)) := fun i j =>
      lt_min (sub_pos.mpr (hfBox i j).1) (sub_pos.mpr (hfBox i j).2)
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin m) (j : Fin k),
        ε ≤ min ((f i).val (x j) - (I i j).1) ((I i j).2 - (f i).val (x j)) := by
      by_cases hne : (Finset.univ : Finset (Fin m × Fin k)).Nonempty
      · refine ⟨Finset.univ.inf' hne (fun p =>
          min ((f p.1).val (x p.2) - (I p.1 p.2).1) ((I p.1 p.2).2 - (f p.1).val (x p.2))),
          ?_, fun i j => Finset.inf'_le _ (Finset.mem_univ (i, j))⟩
        rw [Finset.lt_inf'_iff]
        intro p _
        exact hpos p.1 p.2
      · refine ⟨1, zero_lt_one, fun i j =>
          False.elim (hne ⟨(i, j), Finset.mem_univ (i, j)⟩)⟩
    rcases hε with ⟨ε, hεpos, hεle⟩
    rcases exists_nat_one_div_lt hεpos with ⟨n, hn⟩
    rcases mem_iUnion₂.mp (hscov k n (mem_univ x)) with ⟨g, hgs, hgx⟩
    refine ⟨g.val, hBoxV fun i j => ?_, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨n, ⟨g, hgs, rfl⟩⟩⟩⟩
    have hlt : |(g.val i).val (x j) - (f i).val (x j)| < ε := (hgx j i).trans hn
    have h1 := (hεle i j).trans (min_le_left _ _)
    have h2 := (hεle i j).trans (min_le_right _ _)
    rw [abs_lt] at hlt
    constructor <;> linarith

/-- Sokolov's preservation theorem: `InSokolovClass X → InSokolovClass (CpSpace X)`. -/
private lemma inSokolovClass_cpSpace {X : Type} [TopologicalSpace X]
    (hX : InSokolovClass X) : InSokolovClass (CpSpace X) := by
  have hret_cp : ∀ (d : ℕ → ℕ) (F : ∀ n : ℕ, Set (Fin (d n) → CpSpace X)),
      (∀ n, IsClosed (F n)) →
      ∃ r : CpSpace X → CpSpace X, Continuous r ∧ (∀ f, r (r f) = r f) ∧
        CountableNetwork (range r) ∧
        ∀ n, ∀ f ∈ F n, (r ∘ f) ∈ F n := by
    intro d F hF
    let Idx := Σ (n : ℕ) (k : ℕ), (Fin k → Fin (d n) → ℚ × ℚ)
    have : Countable Idx := inferInstance
    have : Nonempty Idx := ⟨⟨0, 0, Fin.elim0⟩⟩
    rcases exists_surjective_nat Idx with ⟨enum, henum⟩
    let Z : ∀ idx : Idx, Set (Fin idx.2.1 → X) := fun ⟨n, k, Q⟩ =>
      {x : Fin k → X | ∀ g ∈ F n, ∃ (j : Fin k) (i : Fin (d n)),
        (g i).val (x j) ∉ Ioo ((Q j i).1 : ℝ) ((Q j i).2 : ℝ)}
    have hZ_closed : ∀ idx : Idx, IsClosed (Z idx) := by
      rintro ⟨n, k, Q⟩
      rw [← isOpen_compl_iff]
      have heq : (Z ⟨n, k, Q⟩)ᶜ = ⋃ g ∈ F n,
          ⋂ j : Fin k, ⋂ i : Fin (d n),
            (fun x : Fin k → X => (g i).val (x j)) ⁻¹' Ioo ((Q j i).1 : ℝ) ((Q j i).2 : ℝ) := by
        ext x
        simp only [Z, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage,
          exists_prop]
        push Not
        rfl
      rw [heq]
      refine isOpen_biUnion fun g _ => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun i => ?_
      exact isOpen_Ioo.preimage ((g i).property.comp (continuous_apply j))
    rcases hX.exists_retraction (fun m => (enum m).2.1) (fun m => Z (enum m))
      (fun m => hZ_closed (enum m)) with ⟨r, hr_cont, hr_idem, hr_net, hr_pres⟩
    let rstar : CpSpace X → CpSpace X := dualRetract r hr_cont
    refine ⟨rstar, continuous_dualRetract r hr_cont, dualRetract_idem hr_cont hr_idem,
      hasCountableNetwork_range_dualRetract hr_cont hr_idem hr_net, ?_⟩
    intro n f hf
    rw [← (hF n).closure_eq, mem_closure_iff]
    intro U hU hrfU
    rcases exists_cpBox_subset hU hrfU with ⟨k, x, I, hrfBox, hBoxU⟩
    let Q : Fin k → Fin (d n) → ℚ × ℚ := fun j i => I i j
    rcases henum ⟨n, k, Q⟩ with ⟨m, hm⟩
    have hx_notZ : x ∉ Z ⟨n, k, Q⟩ := by
      intro hxZ
      have hrxZ : r ∘ x ∈ Z ⟨n, k, Q⟩ := by
        have hpres_m := hr_pres m
        rw [hm] at hpres_m
        exact hpres_m x hxZ
      rcases hrxZ f hf with ⟨j, i, hbad⟩
      exact hbad (hrfBox i j)
    simp only [Z, mem_ofPred_eq] at hx_notZ
    push Not at hx_notZ
    rcases hx_notZ with ⟨g, hgFn, hgQ⟩
    exact ⟨g, hBoxU (fun i j => hgQ j i), hgFn⟩
  refine ⟨?_, ?_, hret_cp⟩
  · -- (S1) LindelofSpace (Fin m → CpSpace X)
    intro m
    refine ⟨isLindelof_iff_countable_subcover.mpr ?_⟩
    intro ι U hU hcov
    let Idx := Σ (d : ℕ), (Fin m → Fin d → ℚ × ℚ)
    have : Countable Idx := inferInstance
    have : Nonempty Idx := ⟨⟨0, fun _ => Fin.elim0⟩⟩
    rcases exists_surjective_nat Idx with ⟨enum, henum⟩
    let A : ∀ idx : Idx, Set (Fin idx.1 → X) := fun ⟨d, I⟩ =>
      {x : Fin d → X | ∃ i : ι, cpBox x I ⊆ U i}
    let F : ∀ idx : Idx, Set (Fin idx.1 → X) := fun idx => closure (A idx)
    rcases hX.exists_retraction (fun k => (enum k).1) (fun k => F (enum k))
      (fun _ => isClosed_closure) with ⟨r, hr_cont, hr_idem, hr_net, hr_pres⟩
    let rstar : CpSpace X → CpSpace X := dualRetract r hr_cont
    have hrstar_net : CountableNetwork (range rstar) :=
      hasCountableNetwork_range_dualRetract hr_cont hr_idem hr_net
    have hpow_net : CountableNetwork (Fin m → range rstar) :=
      hasCountableNetwork_pi_fin hrstar_net m
    have hpow_lind : LindelofSpace (Fin m → range rstar) :=
      isLindelof_of_hasCountableNetwork hpow_net
    let emb : (Fin m → range rstar) → (Fin m → CpSpace X) := fun f j => (f j).val
    have hemb_cont : Continuous emb :=
      continuous_pi fun j => continuous_subtypeVal.comp (continuous_apply j)
    let BoxIdx := Σ (idx : Idx), A idx
    let V : BoxIdx → Set (Fin m → range rstar) := fun b =>
      emb ⁻¹' cpBox b.2.val b.1.2
    have hV_open : ∀ b : BoxIdx, IsOpen (V b) := fun b =>
      (isOpen_cpBox b.2.val b.1.2).preimage hemb_cont
    have hV_cov : (univ : Set (Fin m → range rstar)) ⊆ ⋃ b : BoxIdx, V b := by
      intro f _
      rcases mem_iUnion.mp (hcov (mem_univ (emb f))) with ⟨i, hi⟩
      rcases exists_cpBox_subset (hU i) hi with ⟨d, x, I, hfBox, hBoxU⟩
      exact mem_iUnion.mpr ⟨⟨⟨d, I⟩, ⟨x, i, hBoxU⟩⟩, hfBox⟩
    rcases isLindelof_iff_countable_subcover.mp (isLindelof_univ (X := Fin m → range rstar))
      V hV_open hV_cov with ⟨S, hScnt, hScov⟩
    have hpickC : ∀ b : BoxIdx, ∃ C : Set (Fin b.1.1 → X),
        C ⊆ A b.1 ∧ C.Countable ∧ (r ∘ b.2.val) ∈ closure C := by
      intro b
      rcases henum b.1 with ⟨k, hk⟩
      have hrxF : r ∘ b.2.val ∈ F b.1 := by
        have hpres_k := hr_pres k
        rw [hk] at hpres_k
        exact hpres_k b.2.val (subset_closure b.2.property)
      exact hX.tight_pow b.1.1 (A b.1) (r ∘ b.2.val) hrxF
    choose C hCsub hCcnt hCclos using hpickC
    let pickU : ∀ (idx : Idx) (z : Fin idx.1 → X), z ∈ A idx → ι := fun _ _ hz =>
      Classical.choose hz
    have hpickU : ∀ (idx : Idx) (z : Fin idx.1 → X) (hz : z ∈ A idx),
        cpBox z idx.2 ⊆ U (pickU idx z hz) := fun _ _ hz => Classical.choose_spec hz
    let sub : Set ι := ⋃ b ∈ S, ⋃ z : C b, {pickU b.1 z.val (hCsub b z.property)}
    have hsub_cnt : sub.Countable := by
      refine hScnt.biUnion fun b _ => ?_
      have : Countable (C b) := (hCcnt b).to_subtype
      exact countable_iUnion fun _ => countable_singleton _
    refine ⟨sub, hsub_cnt, fun f _ => ?_⟩
    let rf : Fin m → range rstar := fun j => ⟨rstar (f j), ⟨f j, rfl⟩⟩
    rcases mem_iUnion₂.mp (hScov (mem_univ rf)) with ⟨b, hbS, hrfb⟩
    let W : Set (Fin b.1.1 → X) :=
      {z : Fin b.1.1 → X | ∀ (j : Fin m) (l : Fin b.1.1),
        (f j).val (z l) ∈ Ioo ((b.1.2 j l).1 : ℝ) ((b.1.2 j l).2 : ℝ)}
    have hW_open : IsOpen W := by
      have heq : W = ⋂ j : Fin m, ⋂ l : Fin b.1.1,
          (fun z : Fin b.1.1 → X => (f j).val (z l)) ⁻¹'
            Ioo ((b.1.2 j l).1 : ℝ) ((b.1.2 j l).2 : ℝ) := by
        ext z; simp only [mem_Ioo, mem_ofPred_eq, mem_iInter, mem_preimage, W]
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun l =>
        isOpen_Ioo.preimage ((f j).property.comp (continuous_apply l))
    have hrxW : r ∘ b.2.val ∈ W := fun j l => hrfb j l
    rcases (mem_closure_iff.mp (hCclos b)) W hW_open hrxW with ⟨z, hzW, hzC⟩
    have hi_mem : pickU b.1 z (hCsub b hzC) ∈ sub :=
      mem_iUnion₂.mpr ⟨b, hbS, mem_iUnion.mpr ⟨⟨z, hzC⟩, rfl⟩⟩
    exact mem_iUnion₂.mpr ⟨pickU b.1 z (hCsub b hzC), hi_mem,
      hpickU b.1 z (hCsub b hzC) hzW⟩
  · exact hasCountableTightness_pi_fin_cpSpace hX

/-! ### 5. Proof of `InSokolovClass KSpace` -/

/-- Direct proof of countable tightness of `KSpace`. -/
private lemma hasCountableTightness_KSpace : HasCountableTightness KSpace := by
  classical
  intro S x hx
  induction x using OnePoint.rec with
  | infty =>
    by_cases hinf : (OnePoint.infty : KSpace) ∈ S
    · exact ⟨{OnePoint.infty}, singleton_subset_iff.mpr hinf, countable_singleton _,
        subset_closure rfl⟩
    · let T : Set YSpace := OnePoint.some ⁻¹' S
      have hST : OnePoint.some '' T = S := by
        ext z
        induction z using OnePoint.rec with
        | infty => simp only [mem_image, OnePoint.coe_ne_infty, and_false, exists_false, hinf]
        | coe y => simp only [mem_image, mem_preimage, OnePoint.some_eq_iff, exists_eq_right, T]
      have hT_not_comp : ∀ K : Set YSpace, IsCompact K → ¬ T ⊆ K :=
        mem_closure_infty_iff.mp (hST.symm ▸ hx)
      by_cases hAinf : {y : YSpace | y ∈ T ∧ y.val ∈ statA}.Infinite
      · let emb := hAinf.natEmbedding
        let C_Y : Set YSpace := range (fun n => (emb n).val)
        refine ⟨OnePoint.some '' C_Y, ?_, (countable_range _).image _, ?_⟩
        · rintro _ ⟨y, ⟨n, rfl⟩, rfl⟩
          exact (emb n).property.1
        · rw [mem_closure_infty_iff]
          intro K hK hsub
          have hinfC : C_Y.Infinite :=
            Set.infinite_range_of_injective (Subtype.val_injective.comp emb.injective)
          have hsubA : C_Y ⊆ {y : YSpace | y ∈ K ∧ y.val ∈ statA} := by
            rintro _ ⟨n, rfl⟩
            exact ⟨hsub ⟨n, rfl⟩, (emb n).property.2⟩
          exact hinfC ((isCompact_YSpace_finite_statA hK).subset hsubA)
      · rw [Set.not_infinite] at hAinf
        let T' : Set YSpace := {y : YSpace | y ∈ T ∧ IsSuccOrd y.val}
        let E : Set OmegaOne :=
          {α : OmegaOne | ∃ hα : α ∈ statA, (T' ∩ ladNbhd α hα 0).Infinite}
        by_cases hEinf : E.Infinite
        · let emb := hEinf.natEmbedding
          let C_Y : Set YSpace :=
            ⋃ n : ℕ, T' ∩ ladNbhd (emb n).val (emb n).property.1 0
          refine ⟨OnePoint.some '' C_Y, ?_, ?_, ?_⟩
          · rintro _ ⟨y, hyC, rfl⟩
            rcases mem_iUnion.mp hyC with ⟨n, hyT', _⟩
            exact hyT'.1
          · refine (countable_iUnion fun n => ?_).image _
            exact (countable_ladNbhd _ _ 0).mono inter_subset_right
          · rw [mem_closure_infty_iff]
            intro K hK hsub
            have hE0_sub : range (fun n => yLim (emb n).property.1) ⊆
                {y : YSpace | y ∈ K ∧ y.val ∈ statA} := by
              rintro _ ⟨n, rfl⟩
              refine ⟨?_, (emb n).property.1⟩
              rw [← hK.isClosed.closure_eq, mem_closure_iff]
              intro U hU hmem
              rcases (isOpen_YSpace_iff.mp hU) (emb n).val (emb n).property.1 hmem with ⟨N, hN⟩
              have hdiff_fin : (ladNbhd (emb n).val (emb n).property.1 0 \
                  ladNbhd (emb n).val (emb n).property.1 N).Finite := by
                have hsub_fin : ladNbhd (emb n).val (emb n).property.1 0 \
                    ladNbhd (emb n).val (emb n).property.1 N ⊆
                    ladderY (emb n).val (emb n).property.1 '' Set.Iio N := by
                  rintro y ⟨hy0, hyN⟩
                  rcases hy0 with rfl | ⟨m, _, rfl⟩
                  · exact False.elim (hyN (mem_ladNbhd_self _ _ N))
                  · by_cases hm : m < N
                    · exact ⟨m, hm, rfl⟩
                    · exact False.elim (hyN (Or.inr ⟨m, Nat.not_lt.mp hm, rfl⟩))
                exact ((Set.finite_Iio N).image _).subset hsub_fin
              have hinfN : (T' ∩ ladNbhd (emb n).val (emb n).property.1 N).Infinite := by
                intro hfinN
                apply (emb n).property.2
                have hunion : T' ∩ ladNbhd (emb n).val (emb n).property.1 0 ⊆
                    (T' ∩ ladNbhd (emb n).val (emb n).property.1 N) ∪
                    (ladNbhd (emb n).val (emb n).property.1 0 \
                      ladNbhd (emb n).val (emb n).property.1 N) := by
                  rintro y ⟨hy1, hy2⟩
                  by_cases hyN : y ∈ ladNbhd (emb n).val (emb n).property.1 N
                  · exact Or.inl ⟨hy1, hyN⟩
                  · exact Or.inr ⟨hy2, hyN⟩
                exact (hfinN.union hdiff_fin).subset hunion
              rcases hinfN.nonempty with ⟨y, hyT', hyN⟩
              have hyU : y ∈ U := by
                rcases hyN with rfl | ⟨m, hm, rfl⟩
                · exact hmem
                · exact hN m hm
              have hyC : y ∈ C_Y := mem_iUnion.mpr ⟨n, hyT', by
                rcases hyN with rfl | ⟨m, _, rfl⟩
                · exact mem_ladNbhd_self _ _ 0
                · exact Or.inr ⟨m, Nat.zero_le m, rfl⟩⟩
              exact ⟨y, hyU, hsub hyC⟩
            have hE0_inf : (range (fun n => yLim (emb n).property.1)).Infinite := by
              refine Set.infinite_range_of_injective fun n₁ n₂ heq => ?_
              exact emb.injective (Subtype.ext (congrArg YSpace.val heq))
            exact hE0_inf ((isCompact_YSpace_finite_statA hK).subset hE0_sub)
        · rw [Set.not_infinite] at hEinf
          let K₀ : Set YSpace :=
            {y : YSpace | y ∈ T ∧ y.val ∈ statA} ∪
              ⋃ (α : OmegaOne) (hα : α ∈ E), ladNbhd α hα.1 0
          have hK₀_comp : IsCompact K₀ := by
            refine hAinf.isCompact.union ?_
            have heq : (⋃ (α : OmegaOne) (hα : α ∈ E), ladNbhd α hα.1 0) =
                ⋃ α ∈ hEinf.toFinset, if hα : α ∈ statA then ladNbhd α hα 0 else ∅ := by
              ext y
              simp only [mem_iUnion, Set.Finite.mem_toFinset]
              constructor
              · rintro ⟨α, hαE, hy⟩
                exact ⟨α, hαE, by simp only [hαE.1, ↓reduceDIte]; exact hy⟩
              · rintro ⟨α, hαE, hy⟩
                simp only [hαE.1, ↓reduceDIte] at hy
                exact ⟨α, hαE, hy⟩
            rw [heq]
            refine hEinf.toFinset.isCompact_biUnion fun α _ => ?_
            split_ifs with hα
            · exact isCompact_ladNbhd α hα 0
            · exact isCompact_empty
          let T'' : Set YSpace := T' \ K₀
          have hT''_inf : T''.Infinite := by
            intro hfin''
            apply hT_not_comp (K₀ ∪ T'') (hK₀_comp.union hfin''.isCompact)
            intro y hyT
            by_cases hyK : y ∈ K₀
            · exact Or.inl hyK
            · rcases y.prop with hsucc | hA
              · exact Or.inr ⟨⟨hyT, hsucc⟩, hyK⟩
              · exact Or.inl (Or.inl ⟨hyT, hA⟩)
          let emb := hT''_inf.natEmbedding
          let C_Y : Set YSpace := range (fun n => (emb n).val)
          refine ⟨OnePoint.some '' C_Y, ?_, (countable_range _).image _, ?_⟩
          · rintro _ ⟨y, ⟨n, rfl⟩, rfl⟩
            exact (emb n).property.1.1
          · rw [mem_closure_infty_iff]
            intro K hK hsub
            rcases isCompact_YSpace_cover hK with ⟨t, ht⟩
            have hC_fin : C_Y.Finite := by
              have hsub' : C_Y ⊆ ⋃ y ∈ t, C_Y ∩ yBasis y 0 := fun z hz => by
                rcases mem_iUnion₂.mp (ht (hsub hz)) with ⟨y, hyt, hzy⟩
                exact mem_iUnion₂.mpr ⟨y, hyt, hz, hzy⟩
              refine (t.finite_toSet.biUnion fun y _ => ?_).subset hsub'
              unfold yBasis
              split_ifs with hyA
              · by_cases hyE : y.val ∈ E
                · have hempty : C_Y ∩ ladNbhd y.val hyA 0 = ∅ := by
                    ext z
                    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
                    rintro ⟨n, rfl⟩ hz
                    exact (emb n).property.2 (Or.inr (mem_iUnion₂.mpr ⟨y.val, hyE, hz⟩))
                  rw [hempty]
                  exact finite_empty
                · have hfin_lad : (T' ∩ ladNbhd y.val hyA 0).Finite := by
                    by_contra hinf_lad
                    exact hyE ⟨hyA, hinf_lad⟩
                  refine hfin_lad.subset fun z ⟨hzC, hzL⟩ => ?_
                  rcases hzC with ⟨n, rfl⟩
                  exact ⟨(emb n).property.1, hzL⟩
              · exact (finite_singleton y).subset inter_subset_right
            exact Set.infinite_range_of_injective (Subtype.val_injective.comp emb.injective) hC_fin
  | coe y =>
    have hnbhd : ∀ n : ℕ, ∃ z ∈ S, z ∈ OnePoint.some '' yBasis y n := by
      intro n
      have hopen : IsOpen (OnePoint.some '' yBasis y n) :=
        OnePoint.isOpen_image_coe.mpr (isOpen_yBasis y n)
      have hmem : (OnePoint.some y : KSpace) ∈ OnePoint.some '' yBasis y n :=
        ⟨y, mem_yBasis y n, rfl⟩
      rcases (mem_closure_iff.mp hx) _ hopen hmem with ⟨z, hz1, hz2⟩
      exact ⟨z, hz2, hz1⟩
    choose seq hseqS hseqB using hnbhd
    refine ⟨range seq, range_subset_iff.mpr hseqS, countable_range seq, ?_⟩
    rw [mem_closure_iff]
    intro U hU hyU
    have hpre : OnePoint.some ⁻¹' U ∈ 𝓝 y :=
      (hU.preimage OnePoint.continuous_coe).mem_nhds hyU
    rcases (yBasis_hasBasis y).mem_iff.mp hpre with ⟨N, _, hNsub⟩
    rcases hseqB N with ⟨w, hw, hweq⟩
    exact ⟨seq N, hweq ▸ hNsub hw, ⟨N, rfl⟩⟩

/-- Malykhin's theorem: product of a countably tight space with a compact regular countably tight
space has countable tightness. -/
private lemma hasCountableTightness_prod_of_compact {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [RegularSpace Y]
    (hX : HasCountableTightness X) (hY : HasCountableTightness Y) :
    HasCountableTightness (X × Y) := by
  intro A p hp
  rcases p with ⟨x, y⟩
  let B : Set Y := {y' : Y | ∃ C : Set (X × Y), C ⊆ A ∧ C.Countable ∧ (x, y') ∈ closure C}
  have hyB : y ∈ closure B := by
    by_contra hy_not
    have hcompl : (closure B)ᶜ ∈ 𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hy_not
    rcases exists_mem_nhds_isClosed_subset hcompl with ⟨K, hKnhds, hKclosed, hKsub⟩
    rcases mem_nhds_iff.mp hKnhds with ⟨V, hVK, hVopen, hyV⟩
    let A' : Set (X × Y) := A ∩ (univ ×ˢ V)
    let P : Set X := Prod.fst '' A'
    have hxP : x ∈ closure P := by
      rw [mem_closure_iff]
      intro U hU hxU
      rcases (mem_closure_iff.mp hp) (U ×ˢ V) (hU.prod hVopen) ⟨hxU, hyV⟩ with
        ⟨⟨x', y'⟩, ⟨hx'U, hy'V⟩, hA'⟩
      exact ⟨x', hx'U, ⟨(x', y'), ⟨hA', trivial, hy'V⟩, rfl⟩⟩
    rcases hX P x hxP with ⟨P₀, hP₀sub, hP₀cnt, hxP₀⟩
    have hlift : ∀ u : P₀, ∃ v : Y, (u.val, v) ∈ A' := fun u => by
      rcases hP₀sub u.property with ⟨⟨u', v⟩, hA', heq⟩
      exact ⟨v, heq ▸ hA'⟩
    choose q hq using hlift
    have : Countable P₀ := hP₀cnt.to_subtype
    let C : Set (X × Y) := range (fun u : P₀ => (u.val, q u))
    have hCsubA : C ⊆ A := by
      rintro _ ⟨u, rfl⟩
      exact (hq u).1
    have hCcnt : C.Countable := countable_range _
    have hCsubK : C ⊆ univ ×ˢ K := by
      rintro _ ⟨u, rfl⟩
      exact ⟨trivial, hVK (hq u).2.2⟩
    have hP₀_eq : Prod.fst '' C = P₀ := by
      ext u
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact v.property
      · intro hu; exact ⟨(u, q ⟨u, hu⟩), ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    have hclosed_img : IsClosed (Prod.fst '' closure C) :=
      isClosedMap_fst_of_compactSpace _ isClosed_closure
    have hx_img : x ∈ Prod.fst '' closure C := by
      have hsub_img : P₀ ⊆ Prod.fst '' closure C := by
        rw [← hP₀_eq]
        exact image_mono subset_closure
      exact (hclosed_img.closure_subset_iff.mpr hsub_img) hxP₀
    rcases hx_img with ⟨⟨x', y'⟩, hclC, rfl⟩
    have hy'K : y' ∈ K :=
      ((isClosed_univ.prod hKclosed).closure_subset_iff.mpr hCsubK hclC).2
    have hy'B : y' ∈ B := ⟨C, hCsubA, hCcnt, hclC⟩
    exact hKsub hy'K (subset_closure hy'B)
  rcases hY B y hyB with ⟨D, hDB, hDcnt, hyD⟩
  have hpickC : ∀ d : D, ∃ C : Set (X × Y), C ⊆ A ∧ C.Countable ∧ (x, d.val) ∈ closure C :=
    fun d => hDB d.property
  choose Cd hCdsub hCdcnt hCdcl using hpickC
  have : Countable D := hDcnt.to_subtype
  let C : Set (X × Y) := ⋃ d : D, Cd d
  refine ⟨C, iUnion_subset hCdsub, countable_iUnion hCdcnt, ?_⟩
  have hmk : (x, y) ∈ closure (Prod.mk x '' D) := by
    have hcont : Continuous (Prod.mk x : Y → X × Y) := continuous_const.prodMk continuous_id
    exact image_closure_subset_closure_image hcont ⟨y, hyD, rfl⟩
  have hsub : Prod.mk x '' D ⊆ closure C := by
    rintro _ ⟨d, hdD, rfl⟩
    exact closure_mono (subset_iUnion Cd ⟨d, hdD⟩) (hCdcl ⟨d, hdD⟩)
  exact (isClosed_closure.closure_subset_iff.mpr hsub) hmk

private lemma hasCountableTightness_pi_fin_KSpace :
    ∀ m : ℕ, HasCountableTightness (Fin m → KSpace)
  | 0 => fun A x hx => by
      refine ⟨A, subset_rfl, ?_, hx⟩
      exact Set.to_countable A
  | m + 1 => by
      have ih : HasCountableTightness (Fin m → KSpace) := hasCountableTightness_pi_fin_KSpace m
      have hprod : HasCountableTightness ((Fin m → KSpace) × KSpace) :=
        hasCountableTightness_prod_of_compact ih hasCountableTightness_KSpace
      let e : ((Fin m → KSpace) × KSpace) ≃ₜ (Fin (m + 1) → KSpace) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last m))
          left_inv := fun ⟨g, a⟩ => by
            apply Prod.ext
            · funext i
              simp only [Fin.init, Fin.snoc_castSucc]
            · simp only [Fin.snoc_last]
          right_inv := fun f => Fin.snoc_init_self f
          continuous_toFun := continuous_pi fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.snoc_last]; exact continuous_snd
            · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
          continuous_invFun :=
            (continuous_pi fun j => continuous_apply j.castSucc).prodMk
              (continuous_apply (Fin.last m)) }
      exact hasCountableTightness_of_homeomorph e hprod

open Classical in
/-- Truncation retraction `r_γ` on `KSpace`. -/
private def truncRetract (γ : OmegaOne) : KSpace → KSpace
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some y => if y.val < γ then OnePoint.some y else OnePoint.infty

private lemma truncRetract_idem (γ : OmegaOne) (x : KSpace) :
    truncRetract γ (truncRetract γ x) = truncRetract γ x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe y =>
    simp only [truncRetract]
    split_ifs with h
    · simp only [h, ↓reduceIte]
    · rfl

private lemma continuous_truncRetract {γ : OmegaOne} (hγ : γ ∉ statA) :
    Continuous (truncRetract γ) := by
  let Uγ : Set YSpace := {y : YSpace | y.val < γ}
  have hUγ_open : IsOpen Uγ := by
    rw [isOpen_YSpace_iff]
    intro α hα hmem
    exact ⟨0, fun n _ => (ladder_lt hα n).trans hmem⟩
  have hUγ_closed : IsClosed Uγ := by
    rw [← isOpen_compl_iff, isOpen_YSpace_iff]
    intro α hα hmem
    simp only [Uγ, mem_compl_iff, mem_ofPred_eq, not_lt] at hmem
    have hlt : γ < α := lt_of_le_of_ne hmem (fun heq => hγ (heq ▸ hα))
    rcases ladder_cofinal hα hlt with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    simp only [Uγ, mem_compl_iff, mem_ofPred_eq, not_lt]
    exact le_of_lt (hN.trans_le ((ladder_strictMono hα).monotone hn))
  rw [continuous_def]
  intro V hV
  by_cases hinf : (OnePoint.infty : KSpace) ∈ V
  · have hVinf : (OnePoint.infty : KSpace) ∈ truncRetract γ ⁻¹' V := hinf
    rw [OnePoint.isOpen_iff_of_mem hVinf]
    have hK := (OnePoint.isOpen_iff_of_mem hinf).mp hV
    have heq : (OnePoint.some ⁻¹' (truncRetract γ ⁻¹' V))ᶜ =
        (OnePoint.some ⁻¹' V)ᶜ ∩ Uγ := by
      ext y
      simp only [mem_compl_iff, mem_preimage, mem_inter_iff, Uγ, mem_ofPred_eq, truncRetract]
      split_ifs with hy
      · simp only [hy, and_true]
      · simp only [hinf, not_true_eq_false, hy, and_false]
    rw [heq]
    exact ⟨hK.1.inter hUγ_closed, hK.2.inter_right hUγ_closed⟩
  · have hVinf : (OnePoint.infty : KSpace) ∉ truncRetract γ ⁻¹' V := hinf
    rw [OnePoint.isOpen_iff_of_notMem hVinf]
    have hW := (OnePoint.isOpen_iff_of_notMem hinf).mp hV
    have heq : OnePoint.some ⁻¹' (truncRetract γ ⁻¹' V) =
        (OnePoint.some ⁻¹' V) ∩ Uγ := by
      ext y
      simp only [mem_preimage, mem_inter_iff, Uγ, mem_ofPred_eq, truncRetract]
      split_ifs with hy
      · simp only [hy, and_true]
      · simp only [hinf, hy, and_false]
    rw [heq]
    exact hW.inter hUγ_open

private lemma hasCountableNetwork_range_truncRetract (γ : OmegaOne) :
    CountableNetwork (range (truncRetract γ)) := by
  have hcnt_U : ({y : YSpace | y.val < γ}).Countable := by
    have hinj : Set.InjOn YSpace.val {y : YSpace | y.val < γ} := fun _ _ _ _ h =>
      YSpace.ext_iff.mpr h
    exact (OmegaOne.countable_Iio γ).preimage_of_injOn hinj
  have hcnt_rng : (range (truncRetract γ)).Countable := by
    refine ((countable_singleton OnePoint.infty).union (hcnt_U.image OnePoint.some)).mono ?_
    rintro _ ⟨x, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe y =>
      simp only [truncRetract]
      split_ifs with hy
      · exact Or.inr ⟨y, hy, rfl⟩
      · exact Or.inl rfl
  have : Countable (range (truncRetract γ)) := hcnt_rng.to_subtype
  exact CountableNetwork.of_countable

private lemma isClub_truncRetract_preserves {d : ℕ} {F : Set (Fin d → KSpace)}
    (hF : IsClosed F) :
    IsClub {γ : OmegaOne | ∀ x ∈ F, (truncRetract γ ∘ x) ∈ F} := by
  classical
  refine ⟨?_, ?_⟩
  · -- Closed
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro γ hγ
    simp only [mem_compl_iff, mem_ofPred_eq] at hγ
    push Not at hγ
    rcases hγ with ⟨x, hxF, hrx_notF⟩
    let valOrBot : KSpace → OmegaOne := fun z =>
      OnePoint.rec ⊥ (fun y => y.val) z
    let S : Finset OmegaOne :=
      (Finset.univ.filter fun l : Fin d =>
        ∃ y : YSpace, x l = OnePoint.some y ∧ y.val < γ).image (fun l => valOrBot (x l))
    by_cases hSne : S.Nonempty
    · let β₀ : OmegaOne := S.max' hSne
      have hβ₀_lt : β₀ < γ := by
        rcases Finset.mem_image.mp (Finset.max'_mem S hSne) with ⟨l, hl, hleq⟩
        rcases (Finset.mem_filter.mp hl).2 with ⟨y, hxl, hylt⟩
        have hval : valOrBot (x l) = y.val := by rw [hxl]; rfl
        have hβeq : β₀ = y.val := hleq.symm.trans hval
        exact hβeq ▸ hylt
      have hopen : IsOpen (Ioi β₀ ∩ Iic γ) := isOpen_Ioi.inter (OmegaOne.isOpen_Iic γ)
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨hβ₀_lt, mem_Iic.mpr le_rfl⟩) ?_
      intro γ' ⟨hγ'lo, hγ'hi⟩ hmem
      have heq : truncRetract γ' ∘ x = truncRetract γ ∘ x := by
        funext l
        change truncRetract γ' (x l) = truncRetract γ (x l)
        rcases onePoint_cases (x l) with hxl | ⟨y, hxl⟩
        · rw [hxl]; rfl
        · rw [hxl]
          simp only [truncRetract]
          have hiff : y.val < γ' ↔ y.val < γ := by
            constructor
            · exact fun h => h.trans_le hγ'hi
            · intro hylt
              have hyS : y.val ∈ S := by
                refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ l, y, hxl, hylt⟩, ?_⟩
                rw [hxl]; rfl
              exact (Finset.le_max' S y.val hyS).trans_lt hγ'lo
          simp only [hiff]
      exact hrx_notF (heq ▸ hmem x hxF)
    · refine Filter.mem_of_superset ((OmegaOne.isOpen_Iic γ).mem_nhds (mem_Iic.mpr le_rfl)) ?_
      intro γ' hγ'hi hmem
      have heq : truncRetract γ' ∘ x = truncRetract γ ∘ x := by
        funext l
        change truncRetract γ' (x l) = truncRetract γ (x l)
        rcases onePoint_cases (x l) with hxl | ⟨y, hxl⟩
        · rw [hxl]; rfl
        · rw [hxl]
          have hnotlt : ¬ y.val < γ := fun hylt => by
            apply hSne
            refine ⟨y.val, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
              ⟨Finset.mem_univ l, y, hxl, hylt⟩, ?_⟩⟩
            rw [hxl]; rfl
          have hnotlt' : ¬ y.val < γ' := fun h => hnotlt (h.trans_le hγ'hi)
          simp only [truncRetract, hnotlt, hnotlt', ↓reduceIte]
      exact hrx_notF (heq ▸ hmem x hxF)
  · -- Unbounded
    rw [not_bddAbove_iff]
    intro α₀
    have hδ : ∀ y : Fin d → KSpace, y ∉ F →
        ∃ δ : OmegaOne, ∀ (γ : OmegaOne), δ ≤ γ →
          ∀ x : Fin d → KSpace, truncRetract γ ∘ x = y → x ∉ F := by
      intro y hyF
      rcases isOpen_pi_iff.mp hF.isOpen_compl y hyF with ⟨I, W, hW, hsub⟩
      have hcoord : ∀ l : Fin d, ∃ δl : OmegaOne,
          l ∈ I → ∀ z : KSpace,
            (y l = OnePoint.infty → z = OnePoint.infty ∨
              ∃ u : YSpace, z = OnePoint.some u ∧ δl ≤ u.val) →
            (y l ≠ OnePoint.infty → z = y l) → z ∈ W l := by
        intro l
        by_cases hl : l ∈ I
        · rcases onePoint_cases (y l) with hyl | ⟨v, hyl⟩
          · have hK := (OnePoint.isOpen_iff_of_mem (hyl ▸ (hW l hl).2)).mp (hW l hl).1
            rcases isCompact_YSpace_bddAbove hK.2 with ⟨δl, hδl⟩
            refine ⟨δl, fun _ z hz _ => ?_⟩
            rcases hz hyl with rfl | ⟨u, rfl, hu⟩
            · exact hyl ▸ (hW l hl).2
            · by_contra hnotV
              exact not_lt_of_ge hu (hδl u hnotV)
          · refine ⟨⊥, fun _ z _ hzeq => ?_⟩
            have hne : y l ≠ OnePoint.infty := by rw [hyl]; intro h; cases h
            rw [hzeq hne]
            exact (hW l hl).2
        · exact ⟨⊥, fun h => False.elim (hl h)⟩
      choose δl hδl using hcoord
      refine ⟨Finset.univ.sup δl, fun γ hγ x hrx hxF => ?_⟩
      refine hsub (fun l hl => hδl l hl (x l) ?_ ?_) hxF
      · intro hyl
        have hxl_eq : truncRetract γ (x l) = OnePoint.infty :=
          (congrFun hrx l).trans hyl
        rcases onePoint_cases (x l) with hxl | ⟨u, hxl⟩
        · exact Or.inl hxl
        · rw [hxl] at hxl_eq
          simp only [truncRetract] at hxl_eq
          by_cases hu : u.val < γ
          · simp only [hu, ↓reduceIte] at hxl_eq
            cases hxl_eq
          · exact Or.inr ⟨u, hxl, (Finset.le_sup (f := δl) (Finset.mem_univ l)).trans
              (hγ.trans (not_lt.mp hu))⟩
      · intro hyl
        have hxl_eq : truncRetract γ (x l) = y l := congrFun hrx l
        rcases onePoint_cases (x l) with hxl | ⟨u, hxl⟩
        · rw [hxl] at hxl_eq
          exact False.elim (hyl hxl_eq.symm)
        · rw [hxl] at hxl_eq
          simp only [truncRetract] at hxl_eq
          split_ifs at hxl_eq with hu
          · exact hxl.trans hxl_eq
          · exact False.elim (hyl hxl_eq.symm)
    let δFun : (Fin d → KSpace) → OmegaOne := fun y =>
      if hy : y ∉ F then Classical.choose (hδ y hy) else ⊥
    have hδFun : ∀ y : Fin d → KSpace, y ∉ F → ∀ γ, δFun y ≤ γ →
        ∀ x : Fin d → KSpace, truncRetract γ ∘ x = y → x ∉ F := by
      intro y hy
      simp only [δFun, hy]
      exact Classical.choose_spec (hδ y hy)
    have hstep : ∀ β : OmegaOne, ∃ β' : OmegaOne, β < β' ∧
        ∀ y : Fin d → KSpace, (∀ l, y l ∈ range (truncRetract β)) → δFun y ≤ β' := by
      intro β
      have hcnt_rng : (range (truncRetract β)).Countable := by
        have hcnt_U : ({y : YSpace | y.val < β}).Countable :=
          (OmegaOne.countable_Iio β).preimage_of_injOn (fun _ _ _ _ h => YSpace.ext_iff.mpr h)
        refine ((countable_singleton OnePoint.infty).union (hcnt_U.image OnePoint.some)).mono ?_
        rintro _ ⟨x, rfl⟩
        induction x using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe y =>
          simp only [truncRetract]
          split_ifs with hy
          · exact Or.inr ⟨y, hy, rfl⟩
          · exact Or.inl rfl
      have : Countable (range (truncRetract β)) := hcnt_rng.to_subtype
      let R : Set (Fin d → KSpace) :=
        range (fun g : Fin d → range (truncRetract β) => fun l => (g l).val)
      have hR_cnt : R.Countable := countable_range _
      rcases OmegaOne.bddAbove_of_countable (hR_cnt.image δFun) with ⟨M, hM⟩
      refine ⟨Order.succ (max β M), (le_max_left β M).trans_lt (Order.lt_succ _), fun y hy => ?_⟩
      have hyR : y ∈ R := ⟨fun l => ⟨y l, hy l⟩, rfl⟩
      exact (hM ⟨y, hyR, rfl⟩).trans ((le_max_right β M).trans (le_of_lt (Order.lt_succ _)))
    let seq : ℕ → OmegaOne := Nat.rec (Order.succ α₀) fun _ prev => Classical.choose (hstep prev)
    have hgt : ∀ n, seq n < seq (n + 1) := fun n => (Classical.choose_spec (hstep (seq n))).1
    have hdom : ∀ n (y : Fin d → KSpace), (∀ l, y l ∈ range (truncRetract (seq n))) →
        δFun y ≤ seq (n + 1) := fun n => (Classical.choose_spec (hstep (seq n))).2
    have hmono : StrictMono seq := strictMono_nat_of_lt_succ hgt
    have hbdd : BddAbove (range seq) := OmegaOne.bddAbove_of_countable (countable_range seq)
    let γ : OmegaOne := ⨆ n, seq n
    refine ⟨γ, ?_, (Order.lt_succ α₀).trans_le (le_ciSup hbdd 0)⟩
    intro x hxF
    by_contra hy_notF
    let y : Fin d → KSpace := truncRetract γ ∘ x
    have hcoordN : ∀ l : Fin d, ∃ n : ℕ, y l ∈ range (truncRetract (seq n)) := by
      intro l
      rcases onePoint_cases (x l) with hxl | ⟨u, hxl⟩
      · exact ⟨0, OnePoint.infty, by simp only [y, Function.comp_apply, hxl, truncRetract]⟩
      · by_cases hu : u.val < γ
        · have hex : ∃ n : ℕ, u.val < seq n := by
            by_contra hall
            push Not at hall
            exact not_lt_of_ge (ciSup_le hall) hu
          rcases hex with ⟨n, hn⟩
          refine ⟨n, OnePoint.some u, ?_⟩
          simp only [y, Function.comp_apply, hxl, truncRetract, hu, hn, ↓reduceIte]
        · refine ⟨0, OnePoint.infty, ?_⟩
          simp only [y, Function.comp_apply, hxl, truncRetract, hu, ↓reduceIte]
    choose nCoord hnCoord using hcoordN
    let N : ℕ := Finset.univ.sup nCoord
    have hyN : ∀ l : Fin d, y l ∈ range (truncRetract (seq N)) := by
      intro l
      have hle : seq (nCoord l) ≤ seq N := hmono.monotone (Finset.le_sup (Finset.mem_univ l))
      have hmono_rng : ∀ {β₁ β₂ : OmegaOne}, β₁ ≤ β₂ →
          range (truncRetract β₁) ⊆ range (truncRetract β₂) := by
        intro β₁ β₂ hβ _ ⟨z, hz⟩
        subst hz
        induction z using OnePoint.rec with
        | infty => exact ⟨OnePoint.infty, rfl⟩
        | coe u =>
          by_cases hu : u.val < β₁
          · refine ⟨OnePoint.some u, ?_⟩
            have hu₂ : u.val < β₂ := hu.trans_le hβ
            simp only [truncRetract, hu, hu₂, ↓reduceIte]
          · exact ⟨OnePoint.infty, by simp only [truncRetract, hu, ↓reduceIte]⟩
      exact hmono_rng hle (hnCoord l)
    have hδle : δFun y ≤ γ := (hdom N y hyN).trans (le_ciSup hbdd (N + 1))
    exact hδFun y hy_notF γ hδle x rfl hxF

private lemma inSokolovClass_KSpace : InSokolovClass KSpace where
  lindelof_pow m := inferInstance
  tight_pow m := hasCountableTightness_pi_fin_KSpace m
  exists_retraction d F hF := by
    have hclub : IsClub (⋂ n : ℕ, {γ : OmegaOne | ∀ x ∈ F n, (truncRetract γ ∘ x) ∈ F n}) :=
      isClub_iInter_nat fun n => isClub_truncRetract_preserves (hF n)
    rcases isStationary_statA_compl _ hclub with ⟨γ, hγC, hγnotA⟩
    refine ⟨truncRetract γ, continuous_truncRetract hγnotA, truncRetract_idem γ,
      hasCountableNetwork_range_truncRetract γ, fun n => mem_iInter.mp hγC n⟩

/-! ### 6. Disproof of `CompactIteratedCpLindelofImpliesCorson` -/

/-- Disproof of `CpTheoryAndFunctionSpaces.CompactIteratedCpLindelofImpliesCorson` in pure ZFC,
formalizing Sokolov's 1993 non-Corson compactum `KSpace` whose entire iterated `C_p`-chain
consists of Lindelöf spaces. -/
theorem disproved : ¬ CompactIteratedCpLindelofImpliesCorson := by
  intro h
  have hCorson : CorsonCompactSpace KSpace := by
    refine h KSpace inferInstance inferInstance inferInstance ?_
    intro F _ hF0 hFstep
    have hIn : ∀ n : ℕ, InSokolovClass (F n) := by
      intro n
      induction n with
      | zero =>
        rcases hF0 with ⟨e⟩
        exact inSokolovClass_of_homeomorph e.symm inSokolovClass_KSpace
      | succ n ih =>
        rcases hFstep n with ⟨e⟩
        exact inSokolovClass_of_homeomorph e.symm (inSokolovClass_cpSpace ih)
    intro n
    exact lindelofSpace_of_inSokolovClass (hIn (n + 1))
  exact not_corsonCompactSpace_KSpace hCorson

end TopologyByExample.OpenProblems.Solutions.TbeOp0155

end
end _Consolidated_002

-- Source: TbeOp0224.lean
section _Consolidated_003

/-!
# A metrizable consonant space without a complete compatible metric

Delete one cofinal ladder per countable limit ordinal from a countable power of
the discrete first uncountable ordinal. This uses the idea of Saint Raymond's space
as described by Bouziad, Holá and Zsilinszky in *On hereditary Baireness of the
Vietoris topology* (before Theorem 4.9), here working in the full product.

Stationarity obstructs a complete compatible metric. For consonance we close a countable
initial segment under refinements by finite unions of cylinders and avoid the one deleted
ladder at the closure ordinal by the choice of the initial cylinders.

This file was written by Codex (OpenAI's AI model) working under the direction of Deklan Webster.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TopologicalSpace Order
open TopologyByExample TopologyByExample.OpenProblems
open TopologyByExample.OrdinalCombinatorics
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0224

/-- The alphabet of countable ordinals, with the discrete topology. -/
structure Letter where
  /-- The ordinal underlying the letter. -/
  val : OrdinalCombinatorics.OmegaOne

/-- A short name for the ordinal index type. -/
abbrev Stage := OrdinalCombinatorics.OmegaOne

instance : TopologicalSpace Letter := ⊥
instance : DiscreteTopology Letter := ⟨rfl⟩

/-- The ambient space of sequences. -/
abbrev Ambient := ℕ → Letter

open Classical in
/-- A fixed cofinal ladder below every limit. Outside the limits use a dummy value. -/
def ladder (a : Stage) : Ambient :=
  if h : IsSuccLimit a then fun n => ⟨(Classical.choice (exists_ladder ⟨a, h⟩)).point n⟩
  else fun _ => ⟨a⟩

/-- The indices of deleted points. -/
def limits := {a : Stage | IsSuccLimit a}

/-- The points to delete. -/
def deleted := ladder '' limits

/-- Our space as a subspace of the product. -/
def space : Set Ambient := deletedᶜ

theorem below {a : Stage} (ha : a ∈ limits) (n : ℕ) : (ladder a n).val < a := by
  rw [ladder, dite_eq_left (show IsSuccLimit a from ha)]
  exact (Classical.choice (exists_ladder ⟨a, ha⟩)).below n

theorem cofinal {a : Stage} (ha : a ∈ limits) {b : Stage} (hb : b < a) :
    ∃ i, b < (ladder a i).val := by
  rw [ladder, dite_eq_left (show IsSuccLimit a from ha)]
  exact (Classical.choice (exists_ladder ⟨a, ha⟩)).cofinal b hb

theorem ladder_ne {a b : Stage} (ha : a ∈ limits) (hb : b ∈ limits) (hlt : a < b) :
    ladder b ≠ ladder a := by
  intro he
  obtain ⟨i, hi⟩ := cofinal hb hlt
  rw [he] at hi
  exact hi.not_ge (below ha i).le

theorem cylinder_nhds {x : Ambient} {U : Set Ambient} (hU : U ∈ 𝓝 x) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y, n, rfl⟩, hx, hy⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ => Letter).mem_nhds_iff.mp hU
  exact ⟨n, (PiNat.mem_cylinder_iff_eq.mp hx).symm ▸ hy⟩

theorem cof_ne : Order.cof Stage ≠ ℵ₀ := by
  simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
    Cardinal.aleph0_lt_aleph_one.ne'

/-! ### A stationary set of ladders has a perfect subset in its closure -/

theorem fixed_prefix (n : ℕ) {S : Set Stage} (hS : IsStationary S) (hL : S ⊆ limits) :
    ∃ T ⊆ S, IsStationary T ∧
      ∀ a ∈ T, ∀ b ∈ T, ladder b ∈ PiNat.cylinder (ladder a) n := by
  induction n with
  | zero => exact ⟨S, Subset.rfl, hS, by simp only [PiNat.cylinder_zero, mem_univ, implies_true]⟩
  | succ n ih =>
    obtain ⟨T, hTS, hT, h⟩ := ih
    obtain ⟨c, hc⟩ := exists_isStationary_preimage_singleton cof_ne hT
      (f := fun a => (ladder a n).val)
      (fun _ ha => below (hL (hTS ha)) n)
    refine ⟨{a ∈ T | (ladder a n).val = c}, fun _ ha => hTS ha.1, hc, ?_⟩
    intro a ha b hb i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h a ha.1 b hb.1 i hlt
    · exact congrArg Letter.mk (hb.2.trans ha.2.symm)

theorem preperfect_ladders {S : Set Stage} (hS : IsStationary S) (hL : S ⊆ limits) :
    ∃ A : Set Ambient, A.Nonempty ∧ A ⊆ ladder '' S ∧ Preperfect A := by
  let hit (a : Stage) (n : ℕ) := {b ∈ S | ladder b ∈ PiNat.cylinder (ladder a) n}
  let bad (n : ℕ) := {a ∈ S | ¬ IsStationary (hit a n)}
  have hbad : ¬ IsStationary (⋃ n, bad n) := by
    rw [isStationary_iUnion_iff_of_countable cof_ne]
    rintro ⟨n, hn⟩
    obtain ⟨T, ht, hT, he⟩ := fixed_prefix n hn (fun _ ha => hL ha.1)
    obtain ⟨a, ha⟩ := hT.nonempty
    exact (ht ha).2 (hT.mono fun b hb => ⟨(ht hb).1, he a ha b hb⟩)
  obtain ⟨C, hC, hd⟩ := not_isStationary_iff.mp hbad
  have hmeet : IsStationary (S ∩ C) := by
    intro D hD
    obtain ⟨a, ha, hc, hd⟩ := hS (hC.inter cof_ne hD)
    exact ⟨a, ⟨ha, hc⟩, hd⟩
  refine ⟨ladder '' (S ∩ C), hmeet.nonempty.image _, image_mono inter_subset_left,
    preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ U hU
  obtain ⟨n, hn⟩ := cylinder_nhds hU
  have hs : IsStationary (hit a n) := by
    by_contra h
    exact disjoint_left.mp hd (mem_iUnion.mpr ⟨n, ha.1, h⟩) ha.2
  obtain ⟨b, hb, hbc, hab⟩ := hs (hC.inter_Ioi a)
  exact ⟨ladder b, ⟨hn hb.2, b, ⟨hb.1, hbc⟩, rfl⟩, ladder_ne (hL ha.1) (hL hb.1) hab⟩

/-- A compact set uses only countably many letters, bounding all its ladder indices. -/
theorem countable_compact {K : Set Ambient} (hk : IsCompact K) (h : K ⊆ deleted) :
    K.Countable := by
  let A (i : ℕ) := (fun x : Ambient => x i) '' K
  have hA (i : ℕ) : (A i).Countable :=
    (hk.image (continuous_apply i)).finite_of_discrete.countable
  obtain ⟨b, hb⟩ := exists_bound_of_countable ((countable_iUnion hA).image Letter.val)
  obtain ⟨c, hbc⟩ := exists_gt b
  apply ((to_countable (Iio c)).image ladder).mono
  intro x hx
  obtain ⟨a, ha, rfl⟩ := h hx
  refine ⟨a, lt_of_le_of_lt (le_of_not_gt ?_) hbc, rfl⟩
  intro hba
  obtain ⟨i, hi⟩ := cofinal ha hba
  have hlt : (ladder a i).val < b :=
    hb ⟨_, mem_iUnion.mpr ⟨i, ladder a, hx, rfl⟩, rfl⟩
  exact hi.not_ge hlt.le

theorem no_perfect {K : Set Ambient} (hk : Perfect K) (hne : K.Nonempty) (h : K ⊆ deleted) :
    False := by
  let := upgradeIsCompletelyMetrizable Ambient
  obtain ⟨f, hfk, hf, hinj⟩ := hk.exists_nat_bool_injection hne
  have hct := (countable_compact (isCompact_range hf) (hfk.trans h)).preimage hinj
  rw [preimage_range, countable_univ_iff] at hct
  obtain ⟨g, hg⟩ := countable_iff_exists_surjective.mp hct
  obtain ⟨n, hn⟩ := hg (fun i => !(g i i))
  exact (Bool.not_eq_self _).mp (congrFun hn n).symm

theorem not_completely_metrizable : ¬ IsCompletelyMetrizableSpace space := by
  intro hc
  obtain ⟨U, hu, h⟩ := (isGδ_of_isCompletelyMetrizableSpace (A := space)).eq_iInter_nat
  let S (n : ℕ) := {a ∈ limits | ladder a ∉ U n}
  have hcover : limits ⊆ ⋃ n, S n := by
    intro a ha
    have hn : ladder a ∉ space := fun h => h ⟨a, ha, rfl⟩
    rw [h, mem_iInter] at hn
    obtain ⟨n, hn⟩ := not_forall.mp hn
    exact mem_iUnion.mpr ⟨n, ha, hn⟩
  have hs := (isClub_limitStages.isStationary cof_ne).mono hcover
  obtain ⟨n, hn⟩ := (isStationary_iUnion_iff_of_countable cof_ne).mp hs
  obtain ⟨A, hA, hsub, hp⟩ := preperfect_ladders hn (fun _ ha => ha.1)
  apply no_perfect hp.perfect_closure hA.closure
  have hAc : A ⊆ (U n)ᶜ := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hsub hx
    exact ha.2
  intro x hx
  by_contra hh
  have hmem : x ∈ space := hh
  rw [h] at hmem
  exact closure_minimal hAc (hu n).isClosed_compl hx (mem_iInter.mp hmem n)

/-! ### Refinement by cylinders -/

/-- Restriction of an ambient set to the surviving points. -/
def trace (A : Set Ambient) : Set space := Subtype.val ⁻¹' A

/-- The compact-family condition on unions of opens. -/
def Finitary (H : Set (Set space)) : Prop :=
  ∀ 𝒰 : Set (Set space), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 ∈ H →
    ∃ ℱ : Finset (Set space), (↑ℱ : Set (Set space)) ⊆ 𝒰 ∧ ⋃₀ (↑ℱ : Set (Set space)) ∈ H

/-- One clopen refinement whose trace belongs to the given family. -/
structure Step (H : Set (Set space)) where
  /-- The ambient clopen set. -/
  carrier : Set Ambient
  /-- Clopenness will give both refinements and closed limits. -/
  clopen : IsClopen carrier
  /-- Its trace is in the prescribed family. -/
  good : trace carrier ∈ H

/-- Only finitely many values are used at each of the first `m` coordinates. -/
def Narrow (m : ℕ) (V : Set Ambient) : Prop :=
  ∀ i < m, ((fun x : Ambient => x i) '' V).Finite

theorem cylinder_properties (x : Ambient) (m : ℕ) :
    IsClopen (PiNat.cylinder x m) ∧ Narrow m (PiNat.cylinder x m) := by
  refine ⟨⟨?_, PiNat.isOpen_cylinder _ _ _⟩, ?_⟩
  · rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun _ _ => isClosed_singleton
  · intro i hi
    apply (finite_singleton (x i)).subset
    rintro _ ⟨y, hy, rfl⟩
    exact hy i hi

variable {H : Set (Set space)}

theorem refine_open (hH : Finitary H) (W : Set Ambient) (ho : IsOpen W) (hw : trace W ∈ H)
    (m : ℕ) : ∃ s : Step H, s.carrier ⊆ W ∧ Narrow m s.carrier := by
  let good (V : Set Ambient) := IsClopen V ∧ V ⊆ W ∧ Narrow m V
  let 𝒰 := {U : Set space | ∃ V, good V ∧ trace V = U}
  have hcov : ⋃₀ 𝒰 = trace W := by
    apply Subset.antisymm
    · apply sUnion_subset
      rintro _ ⟨V, hg, rfl⟩
      exact preimage_mono hg.2.1
    · intro x hx
      obtain ⟨k, hk⟩ := cylinder_nhds (ho.mem_nhds (show x.val ∈ W from hx))
      let V := PiNat.cylinder x.val (max k m)
      obtain ⟨hc, hn⟩ := cylinder_properties x.val (max k m)
      have hg : good V := ⟨hc, (PiNat.cylinder_anti _ (le_max_left k m)).trans hk,
        fun i hi => hn i (hi.trans_le (le_max_right _ _))⟩
      exact mem_sUnion.mpr ⟨trace V, ⟨V, hg, rfl⟩, PiNat.self_mem_cylinder _ _⟩
  have hopen : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hg, rfl⟩
    exact hg.1.2.preimage continuous_subtypeVal
  obtain ⟨F, hf, hF⟩ := hH 𝒰 hopen (hcov.symm ▸ hw)
  have rep (i : F) : ∃ V, good V ∧ trace V = i.val := hf i.property
  choose V hv he using rep
  have hfinite : (range V).Finite := finite_range V
  have hg : ∀ A ∈ range V, good A := by
    rintro _ ⟨i, rfl⟩
    exact hv i
  let A := ⋃₀ range V
  have hcl : IsClopen A := by
    refine ⟨?_, isOpen_sUnion fun U hu => (hg U hu).1.2⟩
    rw [show A = ⋃₀ range V from rfl, sUnion_eq_biUnion]
    exact hfinite.isClosed_biUnion fun U hu => (hg U hu).1.1
  have htrace : trace A = ⋃₀ ↑F := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_sUnion.mp (show x.val ∈ A from hx)
      exact mem_sUnion.mpr ⟨i.val, i.property, he i ▸ (show x ∈ trace (V i) from hi)⟩
    · intro hx
      obtain ⟨U, hu, hxu⟩ := mem_sUnion.mp hx
      let i : F := ⟨U, hu⟩
      have hi : x ∈ trace (V i) := by rw [he]; exact hxu
      exact mem_sUnion.mpr ⟨V i, mem_range_self _, hi⟩
  refine ⟨⟨A, hcl, htrace.symm ▸ hF⟩, sUnion_subset (fun U hu => (hg U hu).2.1), ?_⟩
  intro i hi
  change ((fun x : Ambient => x i) '' A).Finite
  rw [show A = ⋃₀ range V from rfl, sUnion_eq_biUnion, image_iUnion₂]
  exact hfinite.biUnion fun U hu => (hg U hu).2.2 i hi

theorem refine_step (hH : Finitary H) (m : ℕ) (a : Stage) (s : Step H) :
    ∃ t : Step H, t.carrier ⊆ s.carrier ∧ Narrow m t.carrier ∧
      (a ∈ limits → ladder a ∉ t.carrier) := by
  by_cases ha : a ∈ limits
  · let V := s.carrier \ {ladder a}
    have ht : trace V = trace s.carrier := by
      apply Subset.antisymm (preimage_mono sdiff_subset)
      intro x hx
      refine ⟨hx, ?_⟩
      intro he
      exact x.property ⟨a, ha, (show x.val = ladder a from he).symm⟩
    obtain ⟨t, hsub, hn⟩ := refine_open hH V (s.clopen.2.sdiff isClosed_singleton)
      (ht.symm ▸ s.good) m
    exact ⟨t, hsub.trans sdiff_subset, hn, fun _ h => (hsub h).2 rfl⟩
  · obtain ⟨t, hsub, hn⟩ := refine_open hH s.carrier s.clopen.2 s.good m
    exact ⟨t, hsub, hn, fun h => (ha h).elim⟩

/-! ### Keeping all histories below one ordinal -/

/-- Given bounds for the outputs of all finite refinement histories, find a countable
limit closed under these bounds. The bounds for the empty histories share a strict
upper bound below that limit. -/
theorem close_histories (f : ℕ → List Stage → Stage) :
    ∃ b δ : Stage, b < δ ∧ δ ∈ limits ∧ (∀ k, f k [] < b) ∧
      ∀ k l, (∃ c < δ, ∀ a ∈ l, a < c) → f k l < δ := by
  obtain ⟨b, hb⟩ := exists_bound_of_countable (countable_range fun k => f k [])
  have hex (c : Stage) :
      ∃ d : Stage, ∀ k (l : List (Iio c)), f k (l.map Subtype.val) < d := by
    let g (z : ℕ × List (Iio c)) := f z.1 (z.2.map Subtype.val)
    obtain ⟨d, hd⟩ := exists_bound_of_countable (countable_range g)
    exact ⟨d, fun k l => hd (mem_range_self (k, l))⟩
  choose d hd using hex
  have hc : IsClub {δ : Stage | ∀ c < δ, d c < δ} :=
    IsClub.diag cof_ne (fun c => isClub_Ioi (d c))
  obtain ⟨δ, ⟨hδ, hcl⟩, hbδ⟩ := ((isClub_limitStages.inter cof_ne hc).inter_Ioi b).nonempty
  refine ⟨b, δ, hbδ, hδ, fun k => hb (mem_range_self k), ?_⟩
  rintro k l ⟨c, hcδ, hl⟩
  let v : List (Iio c) := l.attachWith (· < c) hl
  have he : v.map Subtype.val = l := List.attachWith_map_subtype_val hl
  exact he ▸ (hd c k v).trans (hcl c hcδ)

/-- The history of the first `n` exclusions, latest first. -/
def history (e : ℕ → Stage) : ℕ → List Stage
  | 0 => []
  | n + 1 => e n :: history e n

theorem history_length (e : ℕ → Stage) (n : ℕ) : (history e n).length = n := by
  induction n <;> simp [history, *]

theorem history_bounded {δ b : Stage} (hδ : IsSuccLimit δ) (hb : b < δ)
    {e : ℕ → Stage} (he : ∀ n, e n < δ) (n : ℕ) :
    ∃ c < δ, ∀ a ∈ history e n, a < c := by
  induction n with
  | zero => exact ⟨b, hb, by simp [history]⟩
  | succ n ih =>
    obtain ⟨c, hc, hl⟩ := ih
    obtain ⟨d, hd, hdδ⟩ := hδ.lt_iff_nonempty_Ioo.mp (max_lt hc (he n))
    refine ⟨d, hdδ, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact (le_max_right _ _).trans_lt hd
    · exact (hl a h).trans ((le_max_left _ _).trans_lt hd)

/-- A tree of successive refinements. Its first argument chooses the initial depth.
Each further argument specifies the ladder to be avoided at the next step. -/
def tree (start : ℕ → Step H) (refineAt : ℕ → Stage → Step H → Step H)
    (k : ℕ) : List Stage → Step H
  | [] => start k
  | a :: l => refineAt (l.length + 1) a (tree start refineAt k l)

/-- Which coordinate is bounded at a node of the tree. -/
def coord (k : ℕ) : List Stage → ℕ
  | [] => k
  | _ :: l => l.length

/-- A nested sequence of good clopen sets whose intersection misses every ladder. -/
theorem nested_steps (hH : Finitary H) (W : Set Ambient) (ho : IsOpen W) (hw : trace W ∈ H) :
    ∃ s : ℕ → Step H, (s 0).carrier ⊆ W ∧ Antitone (fun n => (s n).carrier) ∧
      (∀ n, Narrow (n + 1) (s (n + 1)).carrier) ∧ (⋂ n, (s n).carrier) ⊆ space := by
  choose start hstart hns using fun k : ℕ => refine_open hH W ho hw (k + 1)
  choose r hr hnr hav using refine_step hH
  let T := tree start r
  have hF (k : ℕ) (l : List Stage) :
      ((fun x : Ambient => x (coord k l)) '' (T k l).carrier).Finite := by
    cases l with
    | nil => exact hns k k (Nat.lt_succ_self k)
    | cons a l =>
      exact hnr (l.length + 1) a (T k l) l.length (Nat.lt_succ_self l.length)
  have hex (k : ℕ) (l : List Stage) :
      ∃ d : Stage, ∀ x ∈ (T k l).carrier, (x (coord k l)).val < d := by
    obtain ⟨d, hd⟩ := exists_bound_of_countable ((hF k l).countable.image Letter.val)
    exact ⟨d, fun x hx => hd ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  choose f hf using hex
  obtain ⟨b, δ, hb, hδ, h0, hc⟩ := close_histories f
  obtain ⟨k, hk⟩ := cofinal hδ hb
  obtain ⟨u, hu⟩ := (to_countable (Iio δ)).exists_surjective ⟨b, hb⟩
  let e (n : ℕ) := (u n).val
  let s (n : ℕ) := T k (history e n)
  refine ⟨s, hstart k, antitone_nat_of_succ_le ?_, ?_, ?_⟩
  · exact fun n => hr _ (e n) (s n)
  · intro n
    have hh := hnr ((history e n).length + 1) (e n) (s n)
    exact fun i hi => hh i (by rwa [history_length])
  · intro x hx
    have hxs := mem_iInter.mp hx
    rintro ⟨a, ha, rfl⟩
    rcases lt_trichotomy a δ with hlt | rfl | hgt
    · obtain ⟨n, hn⟩ := hu ⟨a, hlt⟩
      have he : e n = a := congrArg Subtype.val hn
      have he' : e n ∈ limits := he.symm ▸ ha
      have havoid : ladder (e n) ∉ (s (n + 1)).carrier :=
        hav _ (e n) (s n) he'
      rw [he] at havoid
      exact havoid (hxs _)
    · have hsmall : (ladder a k).val < b := (hf k [] _ (hxs 0)).trans (h0 k)
      exact hk.not_ge hsmall.le
    · obtain ⟨i, hi⟩ := cofinal ha hgt
      have he : ∀ n, e n < δ := fun n => (u n).property
      have hbnd := hc k _ (history_bounded hδ hb he (i + 1))
      have hsmall := (hf k (history e (i + 1)) _ (hxs (i + 1))).trans hbnd
      have heq : coord k (history e (i + 1)) = i := history_length e i
      rw [heq] at hsmall
      exact hi.not_ge hsmall.le

/-! ### From the nested sets to a compact generator -/

theorem compact_inter {s : ℕ → Step H}
    (hn : ∀ n, Narrow (n + 1) (s (n + 1)).carrier) :
    IsCompact (⋂ n, (s n).carrier) := by
  let R (i : ℕ) := (fun x : Ambient => x i) '' (s (i + 1)).carrier
  have hR (i : ℕ) : (R i).Finite := hn i i (Nat.lt_succ_self i)
  have hcompact := isCompact_pi_infinite (fun i => (hR i).isCompact)
  refine hcompact.of_isClosed_subset (isClosed_iInter fun i => (s i).clopen.1) ?_
  intro x hx i
  exact ⟨x, mem_iInter.mp hx (i + 1), rfl⟩

/-- Every ambient open neighborhood of the intersection contains a whole step.
A sequence of counterexamples is contained in a product of finite sets, since
only finitely many initial terms can violate each finite coordinate restriction. -/
theorem captures_open {s : ℕ → Step H} (ha : Antitone (fun n => (s n).carrier))
    (hn : ∀ n, Narrow (n + 1) (s (n + 1)).carrier) {V : Set Ambient} (ho : IsOpen V)
    (hv : (⋂ n, (s n).carrier) ⊆ V) : ∃ n, (s n).carrier ⊆ V := by
  by_contra h
  have hex (n : ℕ) : ∃ x ∈ (s n).carrier, x ∉ V := not_subset.mp fun hh => h ⟨n, hh⟩
  choose x hx hne using hex
  let R (i : ℕ) := (fun y : Ambient => y i) '' (s (i + 1)).carrier ∪
    (fun n => x n i) '' Iic i
  have hR (i : ℕ) : (R i).Finite :=
    (hn i i (Nat.lt_succ_self i)).union ((finite_Iic i).image _)
  have hseq (n : ℕ) : ∀ i, x n i ∈ R i := by
    intro i
    rcases le_or_gt n i with hni | hin
    · exact Or.inr ⟨n, hni, rfl⟩
    · exact Or.inl ⟨x n, ha hin (hx n), rfl⟩
  have hc := isCompact_pi_infinite (fun i => (hR i).isCompact)
  obtain ⟨a, -, φ, hm, ht⟩ := hc.isSeqCompact (x := x) hseq
  have hout : a ∈ Vᶜ :=
    ho.isClosed_compl.mem_of_tendsto ht (Eventually.of_forall fun n => hne (φ n))
  apply hout
  apply hv
  refine mem_iInter.mpr fun n => (s n).clopen.1.mem_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact ha (hnm.trans (hm.id_le m)) (hx (φ m))

theorem compact_generator (hH : Finitary H)
    (hup : ∀ U ∈ H, ∀ V : Set space, IsOpen V → U ⊆ V → V ∈ H)
    {U : Set space} (ho : IsOpen U) (hu : U ∈ H) :
    ∃ K : Set space, IsCompact K ∧ K ⊆ U ∧
      ∀ V : Set space, IsOpen V → K ⊆ V → V ∈ H := by
  obtain ⟨W, hw, hwU⟩ := isOpen_induced_iff.mp ho
  obtain ⟨s, hs, ha, hn, hK⟩ := nested_steps hH W hw (by rwa [trace, hwU])
  let K := ⋂ n, (s n).carrier
  refine ⟨trace K, ?_, ?_, ?_⟩
  · rw [IsInducing.subtypeVal.isCompact_iff]
    have him : K ⊆ range (Subtype.val : space → Ambient) := by
      rw [Subtype.range_coe]
      exact hK
    rw [trace, image_preimage_eq_of_subset him]
    exact compact_inter hn
  · rw [← hwU]
    exact preimage_mono ((iInter_subset _ 0).trans hs)
  · intro V hV hsub
    obtain ⟨Z, hz, hZ⟩ := isOpen_induced_iff.mp hV
    have hkz : K ⊆ Z := by
      intro x hx
      have hm := hsub (show (⟨x, hK hx⟩ : space) ∈ trace K from hx)
      rw [← hZ] at hm
      exact hm
    obtain ⟨n, hns⟩ := captures_open ha hn hz hkz
    apply hup _ (s n).good V hV
    rw [← hZ]
    exact preimage_mono hns

/-- A ZFC witness to Georgiou, Iliadis and Mynard's Problem 11. -/
theorem solution : CpTheoryAndFunctionSpaces.MetrizableConsonantNotCompletelyMetrizableZFC := by
  refine ⟨space, inferInstance, inferInstance, inferInstance, not_completely_metrizable, ?_⟩
  intro H hopen hup hfin U hu
  exact compact_generator hfin hup (hopen U hu) hu

end TopologyByExample.OpenProblems.Solutions.TbeOp0224

end
end _Consolidated_003

-- Source: TbeOp2719.lean
section _Consolidated_004

/-!
# TBE-OP-2719: a dense metacompact subspace of `C_p(ω₁ + 1)`

Tkachuk's Problem 19 in *Open Problems in Topology II* (Ch. 55, p. 598) asks whether the space
`C_p(ω₁ + 1)` of real continuous functions on the compact ordinal `ω₁ + 1`, with the pointwise
topology, has a dense metacompact subspace. It does (`proved`).

Let `D` be the set of rational step functions `∑ qᵢ · 1_{[0, αᵢ]}` (finitely many terms,
`αᵢ ≤ ω₁`). Each initial segment `[0, α]` is clopen, so these functions are continuous, and
finite interpolation from the top down shows that `D` is dense. The coefficient at `α < ω₁` is
`f(α) - f(α + 1)` and the coefficient at `ω₁` is `f(ω₁)`, so each coefficient is a continuous
function of `f`. Number the rationals injectively, with `0` numbered `0`. For `c ∈ D`, the open
set `W_c` of those `f ∈ D` whose coefficient at each index in the support of `c` avoids the
finitely many rationals numbered below that of `c` contains `c`, and a given `d ∈ D` lies in
`W_c` only for the finitely many `c` whose coefficient numbers are pointwise below those of `d`.
Intersecting each `W_c` with a member of a given open cover containing `c` gives a point-finite
open refinement.

No published source recording this answer was found; it may well be known. The argument and
its Lean proof were written by an AI model (OpenAI's Codex, GPT-6.2 Astra) and checked by
Claude agents and by Lean; they have not been checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2719

open Set Topology Function
open scoped _root_.OnePoint

noncomputable section

private abbrev K := OnePoint OmegaOne
private abbrev Index := WithTop OmegaOne
private abbrev Coeff := Index →₀ ℚ

private def index (x : K) : Index := x
private def point (a : Index) : K := a

private def value (c : Coeff) (a : Index) : ℚ :=
  c.sum fun i q ↦ if a ≤ i then q else 0

private theorem value_single (a i : Index) (q : ℚ) :
    value (Finsupp.single i q) a = if a ≤ i then q else 0 :=
  Finsupp.sum_single_index (by simp only [ite_self])

private theorem value_add (c d : Coeff) (a : Index) :
    value (c + d) a = value c a + value d a :=
  Finsupp.sum_add_index' (by simp) (by intro i q r; split <;> simp)

private theorem clopen_cut (i : Index) : IsClopen {x : K | index x ≤ i} := by
  induction i using WithTop.recTopCoe with
  | top => simpa only [le_top, ofPred_true] using (isClopen_univ : IsClopen (univ : Set K))
  | coe a =>
    have he : {x : K | index x ≤ (a : Index)} =
        ((↑) : OmegaOne → K) '' Iic a := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        change (⊤ : Index) ≤ ↑a ↔ (∞ : K) ∈ _
        simp only [top_le_iff, WithTop.coe_ne_top, mem_image, mem_Iic, OnePoint.coe_ne_infty,
            and_false, exists_const]
      | coe x =>
        change (↑x : Index) ≤ ↑a ↔ OnePoint.some x ∈ _
        simp only [WithTop.coe_le_coe, mem_image, mem_Iic, OnePoint.some_eq_iff, exists_eq_right]
    rw [he]
    exact ⟨((OmegaOne.isCompact_Iic a).image OnePoint.continuous_coe).isClosed,
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (OmegaOne.isOpen_Iic a)⟩

private theorem continuous_value (c : Coeff) :
    Continuous (fun x : K ↦ (value c (index x) : ℝ)) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa only [value, Finsupp.sum_zero_index,
      Rat.cast_zero] using (continuous_const : Continuous (fun _ : K ↦ (0 : ℝ)))
  | add c d hc hd => simpa only [value_add, Rat.cast_add, Pi.add_def] using hc.add hd
  | single i q =>
    have he : (fun x : K ↦ (value (Finsupp.single i q) (index x) : ℝ)) =
        {x : K | index x ≤ i}.indicator (fun _ ↦ (q : ℝ)) := by
      funext x
      by_cases hx : index x ≤ i <;> simp [value_single, hx]
    rw [he]
    exact
      (clopen_cut i).continuous_indicator (continuous_const (y := (q : ℝ)))

private def step (c : Coeff) : CpSpace K :=
  ⟨_, continuous_value c⟩

private theorem interpolate (s : Finset Index) (r : Index → ℚ) :
    ∃ c : Coeff, ∀ a ∈ s, value c a = r a := by
  classical
  induction s using Finset.induction_on_min with
  | empty => exact ⟨0, by simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + Finsupp.single a (r a - value c a), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [value_add, value_single]; simp only [Std.le_refl, ↓reduceIte, add_sub_cancel]
    · rw [value_add, value_single, ite_eq_right (not_le.mpr (ha b hb)), add_zero, hc b hb]

private theorem dense_steps : Dense (range step) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨f, hf⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hV f.val hf
  have hr : ∀ x ∈ s, ∃ q : ℚ, (q : ℝ) ∈ u x := by
    intro x hx
    obtain ⟨_, hq, ⟨q, rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty (u x)
      (hu x hx).1 ⟨_, (hu x hx).2⟩
    exact ⟨q, hq⟩
  choose r hr using hr
  let q (a : Index) : ℚ := if h : point a ∈ s then r _ h else 0
  obtain ⟨c, hc⟩ := interpolate (s.image index) q
  refine ⟨step c, hsub ?_, mem_range_self c⟩
  intro x hx
  change (value c (index x) : ℝ) ∈ u x
  rw [hc _ (Finset.mem_image_of_mem _ hx)]
  simpa [q, point, index, Finset.mem_coe.mp hx] using hr x hx

private def readCoeff (i : Index) (f : CpSpace K) : ℝ :=
  i.recTopCoe (f.val ∞) (fun a ↦ f.val a - f.val (Order.succ a : OmegaOne))

private theorem continuous_readCoeff (i : Index) : Continuous (readCoeff i) := by
  have he (x : K) : Continuous (fun f : CpSpace K ↦ f.val x) :=
    (continuous_apply x).comp continuous_subtypeVal
  induction i using WithTop.recTopCoe with
  | top => exact he ∞
  | coe a => exact (he a).sub (he (Order.succ a : OmegaOne))

private theorem readCoeff_step (i : Index) (c : Coeff) : readCoeff i (step c) = (c i : ℝ) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    induction i using WithTop.recTopCoe <;> simp [readCoeff, step, value]
  | add c d hc hd =>
    induction i using WithTop.recTopCoe with
    | top =>
      simpa only [readCoeff, step, value_add, Rat.cast_add, WithTop.recTopCoe_top, Finsupp.coe_add,
          Pi.add_apply] using congrArg₂ (· + ·) hc hd
    | coe a =>
      simp only [readCoeff, step, WithTop.recTopCoe_coe, value_add, Rat.cast_add, Finsupp.coe_add,
          Pi.add_apply] at hc hd ⊢
      linarith
  | single j q =>
    induction i using WithTop.recTopCoe with
    | top =>
      change (value _ ⊤ : ℝ) = _
      simp only [value_single, top_le_iff, Finsupp.single_apply]
    | coe a =>
      change (value _ (↑a) : ℝ) - (value _ (↑(Order.succ a)) : ℝ) = _
      induction j using WithTop.recTopCoe with
      | top => simp only [value_single, le_top, ↓reduceIte, sub_self, ne_eq, WithTop.coe_ne_top,
          not_false_eq_true, Finsupp.single_eq_of_ne, Rat.cast_zero]
      | coe b =>
        rcases lt_trichotomy a b with h | rfl | h
        · simp only [value_single, WithTop.coe_le_coe, h.le, ↓reduceIte, Order.succ_le_of_lt h,
            sub_self, ne_eq, WithTop.coe_inj, h.ne.symm, not_false_eq_true,
            Finsupp.single_eq_of_ne', Rat.cast_zero]
        · simp only [value_single, Std.le_refl, ↓reduceIte, WithTop.coe_le_coe,
            not_le.mpr (Order.lt_succ a), Rat.cast_zero, sub_zero, Finsupp.single_eq_same]
        · have hh : ¬ Order.succ a ≤ b := not_le.mpr (h.trans (Order.lt_succ a))
          simp only [value_single, WithTop.coe_le_coe, not_le.mpr h, ↓reduceIte, Rat.cast_zero, hh,
              sub_self, ne_eq, WithTop.coe_inj, h.ne, not_false_eq_true, Finsupp.single_eq_of_ne']

private def number (q : ℚ) : ℕ :=
  if q = 0 then 0 else Encodable.encode q + 1

private theorem number_zero : number 0 = 0 := by simp only [number, ↓reduceIte]

private theorem number_injective : Injective number := by
  intro q r h
  by_cases hq : q = 0 <;> by_cases hr : r = 0 <;> simp_all [number]

private def encoded (c : Coeff) : Index →₀ ℕ :=
  c.mapRange number number_zero

private theorem finite_lower (c : Coeff) : {d | encoded d ≤ encoded c}.Finite := by
  apply Set.Finite.of_injOn (t := Icc 0 (encoded c)) (f := encoded)
  · exact fun d hd ↦ ⟨fun _ ↦ Nat.zero_le _, hd⟩
  · exact (Finsupp.mapRange_injective number number_zero number_injective).injOn
  · exact Set.finite_Icc _ _

private def lowerValues (q : ℚ) : Set ℝ :=
  (Rat.cast : ℚ → ℝ) '' {r | number r < number q}

private theorem closed_lowerValues (q : ℚ) : IsClosed (lowerValues q) := by
  exact (((Set.finite_Iio (number q)).preimage number_injective.injOn).image
    (Rat.cast : ℚ → ℝ)).isClosed

private theorem mem_lowerValues (q r : ℚ) : (r : ℝ) ∈ lowerValues q ↔ number r < number q := by
  simp only [lowerValues, mem_image, mem_ofPred_eq, Rat.cast_inj, exists_eq_right]

private abbrev D := range step

private def patch (c : Coeff) : Set D :=
  ⋂ i ∈ c.support, {f : D | readCoeff i f.val ∉ lowerValues (c i)}

private theorem open_patch (c : Coeff) : IsOpen (patch c) := by
  apply c.support.finite_toSet.isOpen_biInter
  intro i _
  exact (closed_lowerValues (c i)).isOpen_compl.preimage
    ((continuous_readCoeff i).comp continuous_subtypeVal)

private theorem patch_iff (c d : Coeff) :
    (⟨step d, mem_range_self d⟩ : D) ∈ patch c ↔ encoded c ≤ encoded d := by
  simp only [patch, mem_iInter, mem_ofPred_eq, readCoeff_step, mem_lowerValues, not_lt]
  constructor
  · intro h i
    by_cases hi : i ∈ c.support
    · exact h i hi
    · simp only [encoded, Finsupp.mapRange_apply, Finsupp.notMem_support_iff.mp hi, number_zero,
        zero_le]
  · exact fun h i _ ↦ h i

private theorem metacompact_steps : MetacompactSpace D := by
  classical
  constructor
  intro U hUo hU
  have hchoose (c : Coeff) : ∃ V ∈ U, (⟨step c, mem_range_self c⟩ : D) ∈ V := by
    apply mem_sUnion.mp
    rw [hU]
    trivial
  choose member hmem hpt using hchoose
  let V (c : Coeff) := member c ∩ patch c
  refine ⟨range V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (hUo _ (hmem c)).inter (open_patch c)
  · apply eq_univ_of_forall
    rintro ⟨_, c, rfl⟩
    exact mem_sUnion.mpr ⟨V c, mem_range_self c, hpt c, (patch_iff c c).mpr le_rfl⟩
  · rintro ⟨_, d, rfl⟩
    apply Set.Finite.of_injOn (f := Subtype.val) _ Subtype.val_injective.injOn
      ((finite_lower d).image V)
    rintro ⟨_, c, rfl⟩ hc
    exact ⟨c, (patch_iff c d).mp hc.2, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨member c, hmem c, inter_subset_left⟩

/-- Rational step functions form a dense metacompact subspace of the ordinal function space. -/
theorem proved : CpTheoryAndFunctionSpaces.CpOmegaOnePlusOneDenseMetacompactSubspace :=
  ⟨D, dense_steps, metacompact_steps⟩

end

end TopologyByExample.OpenProblems.Solutions.TbeOp2719

end
end _Consolidated_004

-- Source: TbeOp2722.lean
section _Consolidated_005

/-!
# TBE-OP-2722: the sequential fan is a Tychonoff `ℝ`-harmonic space that is not locally compact

On `C(S_ω, ℝ)` the compact-open, Isbell and greatest splitting topologies coincide
(F. Jordan, *Coincidence of function space topologies*, Topology Appl. 2009). We prove the chain
`tSplit ≤ tIsbell ≤ compactOpen ≤ tSplit` (Mathlib order: finer is smaller).

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

namespace TopologyByExample.OpenProblems.Solutions.TbeOp2722

open Set Filter Topology TopologyByExample TopologyByExample.SequentialFan
open TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces
open scoped _root_.OnePoint Uniformity

/-- The family of splitting topologies on `C(Y, ℝ)`, as in the problem statement. -/
def splitSet (Y : Type) [TopologicalSpace Y] : Set (TopologicalSpace C(Y, ℝ)) :=
  {t : TopologicalSpace C(Y, ℝ) |
        ∀ (X : Type) [TopologicalSpace X] (g : X × Y → ℝ) (hg : Continuous g),
          @Continuous X C(Y, ℝ) _ t
            (fun x => ⟨fun y => g (x, y),
              hg.comp ((continuous_const : Continuous fun _ : Y => x).prodMk continuous_id)⟩)}

/-- The Isbell subbasis, as in the problem statement. -/
def isbellSub (Y : Type) [TopologicalSpace Y] : Set (Set C(Y, ℝ)) :=
  {S : Set C(Y, ℝ) | ∃ (H : Set (Set Y)) (W : Set ℝ),
          (∀ U ∈ H, IsOpen U) ∧
          (∀ U ∈ H, ∀ V : Set Y, IsOpen V → U ⊆ V → V ∈ H) ∧
          (∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 ∈ H →
            ∃ ℱ : Finset (Set Y),
              (↑ℱ : Set (Set Y)) ⊆ 𝒰 ∧ ⋃₀ (↑ℱ : Set (Set Y)) ∈ H) ∧
          IsOpen W ∧ S = {f : C(Y, ℝ) | {y : Y | f y ∈ W} ∈ H}}

section General

variable {Y : Type} [TopologicalSpace Y]

/-- The Isbell topology is finer than the compact-open topology. -/
theorem isbell_le_co :
    TopologicalSpace.generateFrom (isbellSub Y) ≤ ContinuousMap.compactOpen := by
  rw [ContinuousMap.compactOpen_eq]
  refine le_generateFrom ?_
  rintro _ ⟨K, hK, U, hU, rfl⟩
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨{V | IsOpen V ∧ K ⊆ V}, U, fun V hV => hV.1,
    fun V hV W hW hVW => ⟨hW, hV.2.trans hVW⟩, ?_, hU, ?_⟩
  · intro 𝒰 h𝒰 hU𝒰
    obtain ⟨b, hb𝒰, hbfin, hcover⟩ :=
      hK.elim_finite_subcover_image (c := id) (b := 𝒰) h𝒰
        (by simpa only [id_eq, sUnion_eq_biUnion] using hU𝒰.2)
    refine ⟨hbfin.toFinset, by simpa only [Finite.coe_toFinset] using hb𝒰, ?_, ?_⟩
    · simp only [Finite.coe_toFinset]
      exact isOpen_sUnion fun V hV => h𝒰 V (hb𝒰 hV)
    · simpa only [Finite.coe_toFinset, sUnion_eq_biUnion, id_eq] using hcover
  · ext f
    simp only [mem_ofPred_eq, MapsTo]
    exact ⟨fun h => ⟨hU.preimage f.continuous, fun y hy => h hy⟩, fun h y hy => h.2 hy⟩

/-- The Isbell topology is a splitting topology. -/
theorem isbell_mem_split : TopologicalSpace.generateFrom (isbellSub Y) ∈ splitSet Y := by
  intro X _ g hg
  rw [continuous_generateFrom_iff]
  rintro _ ⟨H, W, hHo, hHup, hHc, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  change {y | g (x0, y) ∈ W} ∈ H at hx0
  set 𝒰 : Set (Set Y) := {B | IsOpen B ∧ ∀ᶠ x in 𝓝 x0, ∀ y ∈ B, g (x, y) ∈ W} with h𝒰def
  have hU𝒰 : {y | g (x0, y) ∈ W} ⊆ ⋃₀ 𝒰 := by
    intro y hy
    have : g ⁻¹' W ∈ 𝓝 (x0, y) := hg.continuousAt.preimage_mem_nhds (hW.mem_nhds hy)
    rw [nhds_prod_eq] at this
    obtain ⟨t1, ht1, t2, ht2, hsub⟩ := mem_prod_iff.1 this
    refine ⟨interior t2, ⟨isOpen_interior, ?_⟩, mem_interior_iff_mem_nhds.2 ht2⟩
    filter_upwards [ht1] with x hx y' hy'
    exact hsub ⟨hx, interior_subset hy'⟩
  have hopen : IsOpen (⋃₀ 𝒰) := isOpen_sUnion fun B hB => hB.1
  obtain ⟨ℱ, hℱ, hℱH⟩ := hHc 𝒰 (fun B hB => hB.1) (hHup _ hx0 _ hopen hU𝒰)
  have hev : ∀ᶠ x in 𝓝 x0, ∀ B ∈ ℱ, ∀ y ∈ B, g (x, y) ∈ W :=
    (eventually_all_finset ℱ).2 fun B hB => (hℱ hB).2
  filter_upwards [hev] with x hx
  refine hHup _ hℱH _ ?_ ?_
  · exact hW.preimage (hg.comp (Continuous.prodMk continuous_const continuous_id))
  · rintro y ⟨B, hB, hy⟩
    exact hx B hB y hy

end General

/-! ### The sequential fan -/

theorem initialSpines_mono {M N : ℕ} (h : M ≤ N) : initialSpines M ⊆ initialSpines N :=
  fun _ hx m n e => (hx m n e).trans_le h

/-- If `s` is not a compact-open neighbourhood of `f`, a sequence outside `s` converges to `f`. -/
theorem exists_seq {f : C(SequentialFan, ℝ)} {s : Set C(SequentialFan, ℝ)} (hs : s ∉ 𝓝 f) :
    ∃ F : ℕ → C(SequentialFan, ℝ), (∀ N, F N ∉ s) ∧ Tendsto F atTop (𝓝 f) := by
  have hV : ∀ N : ℕ, ∃ h, h ∉ s ∧
      ∀ y ∈ initialSpines N, dist (f y) (h y) < 1 / ((N : ℝ) + 1) := by
    intro N
    by_contra! hcon
    apply hs
    have hmem : {fg : C(SequentialFan, ℝ) × C(SequentialFan, ℝ) | ∀ y ∈ initialSpines N,
        (fg.1 y, fg.2 y) ∈ {p : ℝ × ℝ | dist p.1 p.2 < 1 / ((N : ℝ) + 1)}} ∈
          𝓤 C(SequentialFan, ℝ) :=
      (ContinuousMap.hasBasis_compactConvergenceUniformity (α := SequentialFan)
        (β := ℝ)).mem_of_mem
        (i := (initialSpines N, {p : ℝ × ℝ | dist p.1 p.2 < 1 / ((N : ℝ) + 1)}))
        ⟨isCompact_initialSpines N, Metric.dist_mem_uniformity (by positivity)⟩
    filter_upwards [SetRel.ball_mem_nhds f hmem] with h hh
    by_contra hns
    obtain ⟨y, hy, hle⟩ := hcon h hns
    exact absurd (hh y hy) (not_lt.2 (by simpa only [one_div, dist_comm] using hle))
  choose F hFs hF using hV
  refine ⟨F, hFs, ?_⟩
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨M, hKM⟩ := exists_spine_bound_of_isCompact hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (max M N0)] with N hN y hy
  calc dist (f y) (F N y) < 1 / ((N : ℝ) + 1) :=
        hF N y (initialSpines_mono (le_of_max_le_left hN) (hKM hy))
    _ ≤ 1 / ((N0 : ℝ) + 1) := by
        gcongr
        exact_mod_cast le_of_max_le_right hN
    _ < ε := hN0

/-- The map `OnePoint ℕ → C(S_ω, ℝ)` sending `N` to `F N` and `∞` to `f`. -/
def seqMap (F : ℕ → C(SequentialFan, ℝ)) (f : C(SequentialFan, ℝ)) :
    OnePoint ℕ → C(SequentialFan, ℝ) :=
  fun x => Option.elim x f F

@[simp] theorem seqMap_coe (F : ℕ → C(SequentialFan, ℝ)) (f : C(SequentialFan, ℝ)) (N : ℕ) :
    seqMap F f (N : OnePoint ℕ) = F N := rfl

@[simp] theorem seqMap_infty (F : ℕ → C(SequentialFan, ℝ)) (f : C(SequentialFan, ℝ)) :
    seqMap F f (∞ : OnePoint ℕ) = f := rfl

theorem continuous_seqMap {F : ℕ → C(SequentialFan, ℝ)} {f : C(SequentialFan, ℝ)}
    (hF : Tendsto F atTop (𝓝 f)) : Continuous (seqMap F f) := by
  rw [OnePoint.continuous_iff_from_discrete]
  simpa only [seqMap_coe, Nat.cofinite_eq_atTop, seqMap_infty] using hF

/-- The neighbourhoods of `∞` in `OnePoint ℕ` contain a tail. -/
theorem mem_nhds_infty_of {M0 : ℕ} :
    {x : OnePoint ℕ | ∀ N : ℕ, x = (N : OnePoint ℕ) → M0 ≤ N} ∈ 𝓝 (∞ : OnePoint ℕ) := by
  rw [OnePoint.nhds_infty_eq, mem_sup, mem_map, mem_pure]
  refine ⟨?_, fun N h => absurd h.symm (OnePoint.coe_ne_infty N)⟩
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop M0] with N hN N' hN'
  rw [OnePoint.coe_eq_coe] at hN'
  exact hN' ▸ hN

/-- The key continuity: `(x, y) ↦ seqMap F f x y` is continuous on `OnePoint ℕ × S_ω`. -/
theorem continuous_g {F : ℕ → C(SequentialFan, ℝ)} {f : C(SequentialFan, ℝ)}
    (hF : Tendsto F atTop (𝓝 f)) :
    Continuous (fun p : OnePoint ℕ × SequentialFan => seqMap F f p.1 p.2) := by
  have hc := continuous_seqMap hF
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty =>
    rcases eq_vertex_or_exists_pt y with rfl | ⟨m, n, rfl⟩
    · -- the main case
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hε3 : 0 < ε / 3 := by positivity
      have hv : Tendsto (fun N => F N vertex) atTop (𝓝 (f vertex)) :=
        ((continuous_eval_const vertex).tendsto f).comp hF
      obtain ⟨M0, hM0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hv _ hε3)
      have hA := mem_nhds_infty_of (M0 := M0)
      set A := {x : OnePoint ℕ | ∀ N : ℕ, x = (N : OnePoint ℕ) → M0 ≤ N}
      set B := {y : SequentialFan | ∀ x ∈ A, dist (seqMap F f x y) (f vertex) < ε}
      have hB : B ∈ 𝓝 vertex := by
        rw [nhds_vertex, mem_sup, mem_pure, mem_spineFilter]
        refine ⟨?_, fun m => ?_⟩
        · intro x hx
          induction x using OnePoint.rec with
          | infty => simpa only [seqMap_infty, dist_self, gt_iff_lt] using hε
          | coe N =>
            have := hM0 N (hx N rfl)
            simp only [seqMap_coe]
            linarith
        · rw [← eventually_cofinite, Nat.cofinite_eq_atTop]
          have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hF
            _ (isCompact_initialSpines (m + 1)))
          rw [Metric.tendstoUniformlyOn_iff] at hunif
          obtain ⟨Nm, hNm⟩ := eventually_atTop.1 (hunif _ hε3)
          have hpt := tendsto_pt_vertex m (u := id) Function.injective_id
          have hfm : ∀ᶠ n in atTop, dist (f (pt m n)) (f vertex) < ε / 3 :=
            Metric.tendsto_nhds.1 ((f.continuous.tendsto vertex).comp hpt) _ hε3
          have hFm : ∀ᶠ n in atTop, ∀ N ∈ Finset.range Nm,
              dist (F N (pt m n)) (F N vertex) < ε / 3 :=
            (eventually_all_finset _).2 fun N _ =>
              Metric.tendsto_nhds.1 (((F N).continuous.tendsto vertex).comp hpt) _ hε3
          filter_upwards [hfm, hFm] with n h1 h2
          intro x hx
          induction x using OnePoint.rec with
          | infty =>
            simp only [seqMap_infty]
            linarith
          | coe N =>
            simp only [seqMap_coe]
            have hN0 := hM0 N (hx N rfl)
            by_cases hN : N < Nm
            · have h3 := h2 N (Finset.mem_range.2 hN)
              calc dist (F N (pt m n)) (f vertex)
                  ≤ dist (F N (pt m n)) (F N vertex) + dist (F N vertex) (f vertex) :=
                    dist_triangle _ _ _
                _ < ε := by linarith
            · have h3 := hNm N (not_lt.1 hN) (pt m n)
                (pt_mem_initialSpines.2 (Nat.lt_succ_self m))
              rw [dist_comm] at h3
              calc dist (F N (pt m n)) (f vertex)
                  ≤ dist (F N (pt m n)) (f (pt m n)) + dist (f (pt m n)) (f vertex) :=
                    dist_triangle _ _ _
                _ < ε := by linarith
      filter_upwards [prod_mem_nhds hA hB] with p hp
      exact hp.2 p.1 hp.1
    · have hcont : ContinuousAt (fun x => seqMap F f x (pt m n)) ∞ :=
        ((continuous_eval_const (pt m n)).comp hc).continuousAt
      refine (hcont.comp continuousAt_fst).congr ?_
      filter_upwards [prod_mem_nhds univ_mem ((isOpen_singleton_pt m n).mem_nhds rfl)]
        with p hp
      rw [show p.2 = pt m n from hp.2]
      rfl
  | coe N =>
    have hopen : IsOpen ({(N : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      rw [← image_singleton]
      exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
    refine ((F N).continuous.continuousAt.comp continuousAt_snd).congr ?_
    filter_upwards [prod_mem_nhds (hopen.mem_nhds rfl) univ_mem] with p hp
    rw [show p.1 = (N : OnePoint ℕ) from hp.1]
    rfl

/-- A set closed under limits of compact-open convergent sequences (from outside) is open. -/
theorem isOpen_co_of {s : Set C(SequentialFan, ℝ)}
    (h : ∀ (F : ℕ → C(SequentialFan, ℝ)) (f : C(SequentialFan, ℝ)),
      Tendsto F atTop (𝓝 f) → f ∈ s → ∃ N, F N ∈ s) : IsOpen s := by
  refine isOpen_iff_mem_nhds.2 fun f hf => ?_
  by_contra hns
  obtain ⟨F, hFs, hF⟩ := exists_seq hns
  obtain ⟨N, hN⟩ := h F f hF hf
  exact hFs N hN

/-- Every splitting topology on `C(S_ω, ℝ)` is coarser than the compact-open topology. -/
theorem co_le_of_split {t : TopologicalSpace C(SequentialFan, ℝ)}
    (ht : t ∈ splitSet SequentialFan) :
    (ContinuousMap.compactOpen : TopologicalSpace C(SequentialFan, ℝ)) ≤ t := by
  rw [TopologicalSpace.le_def]
  intro s hs
  refine isOpen_co_of fun F f hF hf => ?_
  have hφ := ht (OnePoint ℕ) _ (continuous_g hF)
  have hpre := continuous_def.1 hφ s hs
  have hev := OnePoint.tendsto_coe_infty.eventually (hpre.mem_nhds (x := ∞) hf)
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] at hev
  exact hev.exists

theorem not_locallyCompact : ¬ LocallyCompactSpace SequentialFan := by
  intro h
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (vertex : SequentialFan)
  obtain ⟨N, hN⟩ := exists_spine_bound_of_isCompact hKc
  rw [nhds_vertex, mem_sup] at hK
  have hfin := mem_spineFilter.1 hK.2 N
  exact Set.infinite_univ (hfin.subset fun n _ hn =>
    lt_irrefl N (pt_mem_initialSpines.1 (hN hn)))

/-- Verified resolution of TBE-OP-2722. -/
public theorem proved : TychonoffRHarmonicNotLocallyCompact := by
  refine ⟨SequentialFan, inferInstance, inferInstance, not_locallyCompact, ?_⟩
  intro tSplit tIsbell
  have h1 : tIsbell ≤ ContinuousMap.compactOpen := isbell_le_co
  have h2 : tSplit ≤ tIsbell := sInf_le isbell_mem_split
  have h3 : ContinuousMap.compactOpen ≤ tSplit := le_sInf fun t ht => co_le_of_split ht
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm (h1.trans h3) h2⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp2722

end _Consolidated_005

-- Source: TbeOp3110.lean
section _Consolidated_006

/-!
# TBE-OP-3110: Greatest splitting topology on `C(Y, Z)` need not be regular

We disprove `CpTheoryAndFunctionSpaces.GreatestSplittingTopologyRegular`
(Open Problems in Topology II, Ch. 3, Problem 2, regular case, p. 16): there exist a topological
space `Y` (the Arens–Fort space) and a regular space `Z` (`Bool` with the discrete topology) such
that `C(Y, Z)` equipped with the greatest splitting topology fails to be regular.

## Counterexample and unified theorem

Let `Y = ArensFort` (`∞` together with `(m, n) ∈ ℕ × ℕ`), where `U ⊆ Y` is open iff `∞ ∈ U` implies
that all but finitely many columns `m` miss only finitely many `(m, n)`. Let `Z = Bool` (discrete).
Consider the Scott-open family `H = {U open | ∞ ∈ U ∧ ∀ m, ∃ n, (m, n) ∈ U}` and the Isbell
subbasic neighborhood `G_H = {f ∈ C(Y, Bool) | f ⁻¹' {true} ∈ H}` of the constant map `f₁ ≡ true`.

We prove the unified theorem `not_regular_of_isSplitting_of_isOpen_openGH`: for *any* splitting
topology `t` on `C(Y, Bool)` in which `G_H` is `t`-open, `(C(Y, Bool), t)` is not regular.
Assuming `f₁ ∈ O ⊆ closure_t O ⊆ G_H` with `O` `t`-open:
- **Step A:** Using `X_A = Option ℕ` (`ω + 1` topology), find a column `m₀` such that removing any
  finite subset `F` of column `m₀` from `f₁` stays in `O`.
- **Step B:** Using `X_B(F) = Option {E : Finset ℕ // Disjoint E F}`, for every finite `F` find a
  disjoint finite `E` such that `1_{V_{m₀} ∪ {(m₀, n) | n ∈ E}} ∈ O`, where `V_{m₀}` omits column
  `m₀`.
- **Step C:** Using `X_C = Option (Finset ℕ)`, these functions accumulate at `f* = 1_{V_{m₀}}`,
  forcing `f* ∈ closure_t O ⊆ G_H`, contradicting `V_{m₀} ∉ H`.

Since the Isbell topology is splitting and coarser than the greatest splitting topology `tSplit`,
`G_H` is open in both `tIsbell` and `tSplit`, disproving `GreatestSplittingTopologyRegular` (and,
in companion modules, `TBE-OP-2721`, `TBE-OP-1418`, `TBE-OP-1859`, `TBE-OP-4561`, `TBE-OP-4560`).

This formalization was generated with Gemini 4 Neon in Antigravity and submitted by
Evgenii Pavlov. Codex prepared the submission.
-/

@[expose] public noncomputable section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3110

open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces
open Set Topology

/-- Underlying type of the Arens–Fort space: a limit point `infty` and grid points `pt m n`. -/
inductive ArensFort : Type
  | infty : ArensFort
  | pt : ℕ → ℕ → ArensFort
  deriving DecidableEq

/-- The Arens–Fort topology on `ArensFort`. -/
instance : TopologicalSpace ArensFort where
  IsOpen U :=
    ArensFort.infty ∈ U → ∃ M : ℕ, ∀ m ≥ M, {n : ℕ | ArensFort.pt m n ∉ U}.Finite
  isOpen_univ := fun _ => ⟨0, fun _ _ => by simp⟩
  isOpen_inter U V hU hV h := by
    obtain ⟨M₁, hM₁⟩ := hU h.1
    obtain ⟨M₂, hM₂⟩ := hV h.2
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hsub : {n : ℕ | ArensFort.pt m n ∉ U ∩ V} ⊆
        {n : ℕ | ArensFort.pt m n ∉ U} ∪ {n : ℕ | ArensFort.pt m n ∉ V} := by
      intro n hn
      simp only [mem_ofPred_eq, mem_inter_iff, not_and_or] at hn ⊢
      exact hn
    exact ((hM₁ m (le_of_max_le_left hm)).union (hM₂ m (le_of_max_le_right hm))).subset hsub
  isOpen_sUnion S hS h := by
    rcases h with ⟨U, hUS, hinf⟩
    obtain ⟨M, hM⟩ := hS U hUS hinf
    refine ⟨M, fun m hm => (hM m hm).subset ?_⟩
    intro n hn hU
    exact hn ⟨U, hUS, hU⟩

/-- Any subset of `ArensFort` omitting `infty` is open. -/
lemma isOpen_of_infty_not_mem {S : Set ArensFort} (h : ArensFort.infty ∉ S) : IsOpen S :=
  fun hinf => (h hinf).elim

/-- Any open subset of `ArensFort` containing `infty` is clopen. -/
lemma isClopen_of_isOpen_of_infty_mem {S : Set ArensFort} (hS : IsOpen S)
    (hinf : ArensFort.infty ∈ S) : IsClopen S :=
  ⟨isOpen_compl_iff.mp (isOpen_of_infty_not_mem (fun hc => hc hinf)), hS⟩

/-- Every grid singleton `{pt m n}` is clopen in `ArensFort`. -/
lemma isClopen_singleton_pt (m n : ℕ) : IsClopen ({ArensFort.pt m n} : Set ArensFort) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_of_infty_not_mem (by simp)⟩
  intro _
  refine ⟨0, fun m' _ => ?_⟩
  have hsub : {k : ℕ | ArensFort.pt m' k ∉ ({ArensFort.pt m n} : Set ArensFort)ᶜ} ⊆ {n} := by
    intro k hk
    simp only [mem_ofPred_eq, mem_compl_iff, not_not, mem_singleton_iff,
      ArensFort.pt.injEq] at hk ⊢
    exact hk.2
  exact (finite_singleton n).subset hsub

/-- Continuous indicator function `ArensFort → Bool` of a clopen subset. -/
def clopenInd (S : Set ArensFort) (hS : IsClopen S) : C(ArensFort, Bool) where
  toFun y := @decide (y ∈ S) (Classical.propDecidable _)
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have heq : (fun y => @decide (y ∈ S) (Classical.propDecidable _)) ⁻¹' {false} = Sᶜ := by
        ext y; simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, mem_compl_iff]
      rw [heq]
      exact hS.isClosed.isOpen_compl
    · have heq : (fun y => @decide (y ∈ S) (Classical.propDecidable _)) ⁻¹' {true} = S := by
        ext y; simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq]
      rw [heq]
      exact hS.isOpen

@[simp]
lemma clopenInd_eq_true_iff {S : Set ArensFort} {hS : IsClopen S} {y : ArensFort} :
    clopenInd S hS y = true ↔ y ∈ S := by
  simp only [clopenInd, ContinuousMap.coe_mk, decide_eq_true_eq]

@[simp]
lemma clopenInd_eq_false_iff {S : Set ArensFort} {hS : IsClopen S} {y : ArensFort} :
    clopenInd S hS y = false ↔ y ∉ S := by
  simp only [clopenInd, ContinuousMap.coe_mk, decide_eq_false_iff_not]

/-- The complement of a finite subset of column `m` in `ArensFort`. -/
def complColFinset (m : ℕ) (F : Finset ℕ) : Set ArensFort :=
  {y : ArensFort | ∀ n ∈ F, y ≠ ArensFort.pt m n}

lemma isClopen_complColFinset (m : ℕ) (F : Finset ℕ) : IsClopen (complColFinset m F) := by
  refine isClopen_of_isOpen_of_infty_mem ?_ (fun _ _ => by simp)
  intro _
  refine ⟨0, fun m' _ => ?_⟩
  have hsub : {n : ℕ | ArensFort.pt m' n ∉ complColFinset m F} ⊆ (F : Set ℕ) := by
    intro n hn
    simp only [complColFinset, mem_ofPred_eq, not_forall, not_not] at hn
    rcases hn with ⟨k, hkF, hEq⟩
    cases hEq
    exact hkF
  exact F.finite_toSet.subset hsub

/-- All of `ArensFort` except column `m₀`. -/
def colV (m₀ : ℕ) : Set ArensFort :=
  {y : ArensFort | ∀ n : ℕ, y ≠ ArensFort.pt m₀ n}

/-- `colV m₀` union a finite subset `E` of column `m₀`. -/
def colVUnion (m₀ : ℕ) (E : Finset ℕ) : Set ArensFort :=
  colV m₀ ∪ {y : ArensFort | ∃ n ∈ E, y = ArensFort.pt m₀ n}

lemma isClopen_colV (m₀ : ℕ) : IsClopen (colV m₀) := by
  refine isClopen_of_isOpen_of_infty_mem ?_ (fun _ => by simp)
  intro _
  refine ⟨m₀ + 1, fun m hm => ?_⟩
  have hne : m ≠ m₀ := by omega
  have hemp : {n : ℕ | ArensFort.pt m n ∉ colV m₀} = ∅ := by
    ext n
    simp only [colV, ne_eq, mem_ofPred_eq, ArensFort.pt.injEq, hne, false_and, not_false_eq_true,
        implies_true, not_true_eq_false, ofPred_false, mem_empty_iff_false]
  rw [hemp]
  exact finite_empty

lemma isClopen_colVUnion (m₀ : ℕ) (E : Finset ℕ) : IsClopen (colVUnion m₀ E) := by
  refine isClopen_of_isOpen_of_infty_mem ?_ (Or.inl (fun _ => by simp))
  intro _
  refine ⟨m₀ + 1, fun m hm => ?_⟩
  have hne : m ≠ m₀ := by omega
  have hemp : {n : ℕ | ArensFort.pt m n ∉ colVUnion m₀ E} = ∅ := by
    ext n
    simp only [colVUnion, colV, ne_eq, mem_union, mem_ofPred_eq, ArensFort.pt.injEq, hne,
        false_and, not_false_eq_true, implies_true, and_false, exists_const, or_false,
        not_true_eq_false, ofPred_false, mem_empty_iff_false]
  rw [hemp]
  exact finite_empty

/-- The Scott-open family `H` of open neighborhoods of `infty` meeting every column. -/
def scottH : Set (Set ArensFort) :=
  {U : Set ArensFort | IsOpen U ∧ ArensFort.infty ∈ U ∧ ∀ m : ℕ, ∃ n : ℕ, ArensFort.pt m n ∈ U}

lemma scottH_isOpen : ∀ U ∈ scottH, IsOpen U := fun _ hU => hU.1

lemma scottH_upward : ∀ U ∈ scottH, ∀ V : Set ArensFort, IsOpen V → U ⊆ V → V ∈ scottH := by
  intro U hU V hV hUV
  exact ⟨hV, hUV hU.2.1, fun m => let ⟨n, hn⟩ := hU.2.2 m; ⟨n, hUV hn⟩⟩

lemma scottH_cover_compact :
    ∀ 𝒰 : Set (Set ArensFort), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 ∈ scottH →
      ∃ ℱ : Finset (Set ArensFort), (↑ℱ : Set (Set ArensFort)) ⊆ 𝒰 ∧
        ⋃₀ (↑ℱ : Set (Set ArensFort)) ∈ scottH := by
  classical
  intro 𝒰 h𝒰 hU
  rcases hU.2.1 with ⟨Ustar, hUstarMem, hinf⟩
  obtain ⟨M, hM⟩ := h𝒰 Ustar hUstarMem hinf
  have hcol : ∀ m : Fin M, ∃ U ∈ 𝒰, ∃ n : ℕ, ArensFort.pt m.val n ∈ U := by
    intro m
    obtain ⟨n, hn⟩ := hU.2.2 m.val
    rcases hn with ⟨U, hUm, hpt⟩
    exact ⟨U, hUm, n, hpt⟩
  choose Um hUmMem nm hnm using hcol
  let ℱ : Finset (Set ArensFort) := insert Ustar (Finset.univ.image Um)
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · intro U hUmem
    simp only [ℱ, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ,
      mem_insert_iff, mem_range] at hUmem
    rcases hUmem with rfl | ⟨m, rfl⟩
    · exact hUstarMem
    · exact hUmMem m
  · refine isOpen_sUnion fun U hUmem => h𝒰 U ?_
    simp only [ℱ, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ,
      mem_insert_iff, mem_range] at hUmem
    rcases hUmem with rfl | ⟨m, rfl⟩
    · exact hUstarMem
    · exact hUmMem m
  · exact ⟨Ustar, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hinf⟩
  · intro m
    by_cases hm : m < M
    · refine ⟨nm ⟨m, hm⟩, Um ⟨m, hm⟩, ?_, hnm ⟨m, hm⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩))
    · have hge : M ≤ m := Nat.le_of_not_lt hm
      obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff (hM m hge)).nonempty
      have hnMem : ArensFort.pt m n ∈ Ustar := by
        by_contra hnot
        exact hn.2 hnot
      exact ⟨n, Ustar, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hnMem⟩

/-- The Isbell subbasic open neighborhood `G_H` of the constant `true` map. -/
def openGH : Set C(ArensFort, Bool) :=
  {f : C(ArensFort, Bool) | {y : ArensFort | f y ∈ ({true} : Set Bool)} ∈ scottH}

/-- The constant `true` function in `C(ArensFort, Bool)`. -/
def constTrue : C(ArensFort, Bool) := ContinuousMap.const ArensFort true

lemma constTrue_mem_openGH : constTrue ∈ openGH := by
  have heq : {y : ArensFort | constTrue y ∈ ({true} : Set Bool)} = univ := by
    ext y; simp only [constTrue, ContinuousMap.const_apply, mem_singleton_iff, ofPred_true,
        mem_univ]
  rw [openGH, mem_ofPred_eq, heq]
  exact ⟨isOpen_univ, trivial, fun _ => ⟨0, trivial⟩⟩

/-- Splitting predicate for a topology on `C(ArensFort, Bool)`. -/
def IsSplitting (t : TopologicalSpace C(ArensFort, Bool)) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (g : X × ArensFort → Bool) (hg : Continuous g),
    @Continuous X C(ArensFort, Bool) _ t
      (fun x => ⟨fun y => g (x, y),
        hg.comp ((continuous_const : Continuous fun _ : ArensFort => x).prodMk continuous_id)⟩)

private lemma continuousAt_of_eq_on_open {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {a : α} {U : Set α} (hU : IsOpen U) (ha : a ∈ U) (b : β)
    (hconst : ∀ x ∈ U, f x = b) : ContinuousAt f a := by
  have hfa : f a = b := hconst a ha
  exact (continuousAt_const (y := b)).congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU.mem_nhds ha, fun x hx => (hconst x hx).symm⟩)

/-- Helper space `X_A = Option ℕ` with the `ω + 1` topology. -/
private structure SpaceA where
  val : Option ℕ

private instance : TopologicalSpace SpaceA where
  IsOpen W := SpaceA.mk none ∈ W → {m : ℕ | SpaceA.mk (some m) ∉ W}.Finite
  isOpen_univ := fun _ => by simp only [mem_univ, not_true_eq_false, ofPred_false, finite_empty]
  isOpen_inter U V hU hV h := by
    have hsub : {m : ℕ | SpaceA.mk (some m) ∉ U ∩ V} ⊆
        {m : ℕ | SpaceA.mk (some m) ∉ U} ∪ {m : ℕ | SpaceA.mk (some m) ∉ V} := by
      intro m hm
      simp only [mem_ofPred_eq, mem_inter_iff, not_and_or] at hm ⊢
      exact hm
    exact ((hU h.1).union (hV h.2)).subset hsub
  isOpen_sUnion S hS h := by
    rcases h with ⟨U, hUS, hnone⟩
    refine (hS U hUS hnone).subset ?_
    intro m hm hU
    exact hm ⟨U, hUS, hU⟩

private lemma stepA {t : TopologicalSpace C(ArensFort, Bool)} (hsplit : IsSplitting t)
    {O : Set C(ArensFort, Bool)} (hO : @IsOpen C(ArensFort, Bool) t O) (hf1 : constTrue ∈ O) :
    ∃ m₀ : ℕ, ∀ F : Finset ℕ,
      clopenInd (complColFinset m₀ F) (isClopen_complColFinset m₀ F) ∈ O := by
  by_contra hall
  push Not at hall
  choose F hF using hall
  let h : ℕ → C(ArensFort, Bool) :=
    fun m => clopenInd (complColFinset m (F m)) (isClopen_complColFinset m (F m))
  let gA : SpaceA × ArensFort → Bool := fun p =>
    match p.1.val with
    | none => true
    | some m => h m p.2
  have hgA : Continuous gA := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨x⟩, y⟩
    cases x with
    | none =>
      cases y with
      | infty =>
        let Ustar : Set ArensFort := {z : ArensFort | ∀ m : ℕ, ∀ n ∈ F m, z ≠ ArensFort.pt m n}
        have hUstar : IsOpen Ustar := by
          intro _
          refine ⟨0, fun m _ => ?_⟩
          have hsub : {n : ℕ | ArensFort.pt m n ∉ Ustar} ⊆ (F m : Set ℕ) := by
            intro n hn
            simp only [Ustar, mem_ofPred_eq, not_forall, not_not] at hn
            rcases hn with ⟨m', k, hkF, hEq⟩
            cases hEq
            exact hkF
          exact (F m).finite_toSet.subset hsub
        refine continuousAt_of_eq_on_open (isOpen_univ.prod hUstar)
          ⟨trivial, fun _ _ _ => by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩ true ?_
        rintro ⟨⟨x'⟩, z⟩ ⟨_, hz⟩
        cases x' with
        | none => rfl
        | some m =>
          change h m z = true
          rw [clopenInd_eq_true_iff]
          exact fun n hn => hz m n hn
      | pt m' n' =>
        let W : Set SpaceA := {s : SpaceA | ∀ m ≤ m', s ≠ ⟨some m⟩}
        have hW : IsOpen W := by
          intro _
          have hsub : {m : ℕ | SpaceA.mk (some m) ∉ W} ⊆ Set.Iic m' := by
            intro m hm
            simp only [W, mem_ofPred_eq, not_forall, not_not] at hm
            rcases hm with ⟨k, hk, hEq⟩
            cases hEq
            exact hk
          exact (Set.finite_Iic m').subset hsub
        refine continuousAt_of_eq_on_open (hW.prod (isClopen_singleton_pt m' n').isOpen)
          ⟨fun _ _ => by simp, rfl⟩ true ?_
        rintro ⟨⟨x'⟩, z⟩ ⟨hx', rfl⟩
        cases x' with
        | none => rfl
        | some m =>
          change h m (ArensFort.pt m' n') = true
          rw [clopenInd_eq_true_iff]
          intro n _ hEq
          cases hEq
          exact hx' m' (le_refl m') rfl
    | some m =>
      have hsing : IsOpen ({SpaceA.mk (some m)} : Set SpaceA) := fun h => by simp only [
          mem_singleton_iff, SpaceA.mk.injEq, reduceCtorEq] at h
      have hpre : IsOpen ((h m) ⁻¹' {h m y}) :=
        (h m).continuous.isOpen_preimage _ (isOpen_discrete _)
      refine continuousAt_of_eq_on_open (hsing.prod hpre) ⟨rfl, rfl⟩ (h m y) ?_
      rintro ⟨⟨x'⟩, z⟩ ⟨hx', hz⟩
      cases hx'
      exact hz
  let curA : SpaceA → C(ArensFort, Bool) := fun x =>
    ⟨fun y => gA (x, y),
      hgA.comp ((continuous_const : Continuous fun _ : ArensFort => x).prodMk continuous_id)⟩
  have hcur : @Continuous SpaceA C(ArensFort, Bool) _ t curA := hsplit SpaceA gA hgA
  have hpreO : IsOpen (curA ⁻¹' O) := hcur.isOpen_preimage O hO
  have htop : SpaceA.mk none ∈ curA ⁻¹' O := by
    have heq : curA ⟨none⟩ = constTrue := by ext y; rfl
    rw [mem_preimage, heq]
    exact hf1
  have hfin := hpreO htop
  obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hmMem : SpaceA.mk (some m) ∈ curA ⁻¹' O := by
    by_contra hnot
    exact hm.2 hnot
  have heqm : curA ⟨some m⟩ = h m := by ext y; rfl
  rw [mem_preimage, heqm] at hmMem
  exact hF m hmMem

/-- Helper space `X_B(F) = Option {E : Finset ℕ // Disjoint E F}`. -/
private structure SpaceB (F : Finset ℕ) where
  val : Option {E : Finset ℕ // Disjoint E F}

private instance (F : Finset ℕ) : TopologicalSpace (SpaceB F) where
  IsOpen W := SpaceB.mk none ∈ W →
    ∃ E₀ : {E : Finset ℕ // Disjoint E F}, ∀ E : {E : Finset ℕ // Disjoint E F},
      E₀.val ⊆ E.val → SpaceB.mk (some E) ∈ W
  isOpen_univ := fun _ => ⟨⟨∅, Finset.disjoint_empty_left F⟩, fun _ _ => trivial⟩
  isOpen_inter U V hU hV h := by
    classical
    obtain ⟨E₁, hE₁⟩ := hU h.1
    obtain ⟨E₂, hE₂⟩ := hV h.2
    refine ⟨⟨E₁.val ∪ E₂.val, Finset.disjoint_union_left.mpr ⟨E₁.property, E₂.property⟩⟩,
      fun E hsub => ?_⟩
    exact ⟨hE₁ E (Finset.subset_union_left.trans hsub),
      hE₂ E (Finset.subset_union_right.trans hsub)⟩
  isOpen_sUnion S hS h := by
    rcases h with ⟨U, hUS, hnone⟩
    obtain ⟨E₀, hE₀⟩ := hS U hUS hnone
    exact ⟨E₀, fun E hsub => ⟨U, hUS, hE₀ E hsub⟩⟩

private lemma stepB {t : TopologicalSpace C(ArensFort, Bool)} (hsplit : IsSplitting t)
    {O : Set C(ArensFort, Bool)} (hO : @IsOpen C(ArensFort, Bool) t O)
    {m₀ : ℕ} (F : Finset ℕ)
    (hfF : clopenInd (complColFinset m₀ F) (isClopen_complColFinset m₀ F) ∈ O) :
    ∃ E : Finset ℕ, Disjoint E F ∧
      clopenInd (colVUnion m₀ E) (isClopen_colVUnion m₀ E) ∈ O := by
  let fF : C(ArensFort, Bool) := clopenInd (complColFinset m₀ F) (isClopen_complColFinset m₀ F)
  let gB : SpaceB F × ArensFort → Bool := fun p =>
    match p.1.val with
    | none => fF p.2
    | some E => clopenInd (colVUnion m₀ E.val) (isClopen_colVUnion m₀ E.val) p.2
  have hgB : Continuous gB := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨x⟩, y⟩
    cases x with
    | none =>
      by_cases hy : y ∈ colV m₀
      · refine continuousAt_of_eq_on_open (isOpen_univ.prod (isClopen_colV m₀).isOpen)
          ⟨trivial, hy⟩ true ?_
        rintro ⟨⟨x'⟩, z⟩ ⟨_, hz⟩
        cases x' with
        | none =>
          change fF z = true
          rw [clopenInd_eq_true_iff]
          exact fun n _ => hz n
        | some E =>
          change clopenInd (colVUnion m₀ E.val) _ z = true
          rw [clopenInd_eq_true_iff]
          exact Or.inl hz
      · simp only [colV, mem_ofPred_eq, not_forall, not_not] at hy
        rcases hy with ⟨n, rfl⟩
        by_cases hnF : n ∈ F
        · refine continuousAt_of_eq_on_open
            (isOpen_univ.prod (isClopen_singleton_pt m₀ n).isOpen) ⟨trivial, rfl⟩ false ?_
          rintro ⟨⟨x'⟩, z⟩ ⟨_, rfl⟩
          cases x' with
          | none =>
            change fF (ArensFort.pt m₀ n) = false
            rw [clopenInd_eq_false_iff]
            intro hmem
            exact hmem n hnF rfl
          | some E =>
            change clopenInd (colVUnion m₀ E.val) _ (ArensFort.pt m₀ n) = false
            rw [clopenInd_eq_false_iff]
            rintro (hV | ⟨k, hkE, hEq⟩)
            · exact hV n rfl
            · cases hEq
              exact Finset.disjoint_left.mp E.property hkE hnF
        · let W : Set (SpaceB F) :=
            {s : SpaceB F | match s.val with | none => True | some E => n ∈ E.val}
          have hW : IsOpen W := fun _ =>
            ⟨⟨{n}, Finset.disjoint_singleton_left.mpr hnF⟩, fun E hsub => hsub (by simp)⟩
          refine continuousAt_of_eq_on_open (hW.prod (isClopen_singleton_pt m₀ n).isOpen)
            ⟨trivial, rfl⟩ true ?_
          rintro ⟨⟨x'⟩, z⟩ ⟨hx', rfl⟩
          cases x' with
          | none =>
            change fF (ArensFort.pt m₀ n) = true
            rw [clopenInd_eq_true_iff]
            intro k hkF hEq
            cases hEq
            exact hnF hkF
          | some E =>
            change clopenInd (colVUnion m₀ E.val) _ (ArensFort.pt m₀ n) = true
            rw [clopenInd_eq_true_iff]
            exact Or.inr ⟨n, hx', rfl⟩
    | some E =>
      let fE := clopenInd (colVUnion m₀ E.val) (isClopen_colVUnion m₀ E.val)
      have hsing : IsOpen ({SpaceB.mk (some E)} : Set (SpaceB F)) := fun h => by simp only [
          mem_singleton_iff, SpaceB.mk.injEq, reduceCtorEq] at h
      have hpre : IsOpen (fE ⁻¹' {fE y}) := fE.continuous.isOpen_preimage _ (isOpen_discrete _)
      refine continuousAt_of_eq_on_open (hsing.prod hpre) ⟨rfl, rfl⟩ (fE y) ?_
      rintro ⟨⟨x'⟩, z⟩ ⟨hx', hz⟩
      cases hx'
      exact hz
  let curB : SpaceB F → C(ArensFort, Bool) := fun x =>
    ⟨fun y => gB (x, y),
      hgB.comp ((continuous_const : Continuous fun _ : ArensFort => x).prodMk continuous_id)⟩
  have hcur : @Continuous (SpaceB F) C(ArensFort, Bool) _ t curB := hsplit (SpaceB F) gB hgB
  have hpreO : IsOpen (curB ⁻¹' O) := hcur.isOpen_preimage O hO
  have htop : SpaceB.mk none ∈ curB ⁻¹' O := by
    have heq : curB ⟨none⟩ = fF := by ext y; rfl
    rw [mem_preimage, heq]
    exact hfF
  obtain ⟨E₀, hE₀⟩ := hpreO htop
  have hmem := hE₀ E₀ (Finset.Subset.refl _)
  have heqE : curB ⟨some E₀⟩ =
      clopenInd (colVUnion m₀ E₀.val) (isClopen_colVUnion m₀ E₀.val) := by
    ext y; rfl
  rw [mem_preimage, heqE] at hmem
  exact ⟨E₀.val, E₀.property, hmem⟩

/-- Helper space `X_C = Option (Finset ℕ)`. -/
private structure SpaceC where
  val : Option (Finset ℕ)

private instance : TopologicalSpace SpaceC where
  IsOpen W := SpaceC.mk none ∈ W →
    ∃ F₀ : Finset ℕ, ∀ F : Finset ℕ, F₀ ⊆ F → SpaceC.mk (some F) ∈ W
  isOpen_univ := fun _ => ⟨∅, fun _ _ => trivial⟩
  isOpen_inter U V hU hV h := by
    classical
    obtain ⟨F₁, hF₁⟩ := hU h.1
    obtain ⟨F₂, hF₂⟩ := hV h.2
    exact ⟨F₁ ∪ F₂, fun F hsub =>
      ⟨hF₁ F (Finset.subset_union_left.trans hsub),
       hF₂ F (Finset.subset_union_right.trans hsub)⟩⟩
  isOpen_sUnion S hS h := by
    rcases h with ⟨U, hUS, hnone⟩
    obtain ⟨F₀, hF₀⟩ := hS U hUS hnone
    exact ⟨F₀, fun F hsub => ⟨U, hUS, hF₀ F hsub⟩⟩

/-- Unified theorem: no splitting topology on `C(ArensFort, Bool)` containing `openGH` is
regular. -/
theorem not_regular_of_isSplitting_of_isOpen_openGH
    (t : TopologicalSpace C(ArensFort, Bool))
    (hsplit : IsSplitting t) (hGH : @IsOpen C(ArensFort, Bool) t openGH) :
    ¬ @RegularSpace C(ArensFort, Bool) t := by
  intro hReg
  let _ : TopologicalSpace C(ArensFort, Bool) := t
  obtain ⟨C, ⟨hCmem, hCclosed⟩, hCsub⟩ :=
    (closed_nhds_basis constTrue).mem_iff.mp (hGH.mem_nhds constTrue_mem_openGH)
  let O : Set C(ArensFort, Bool) := interior C
  have hO_open : IsOpen O := isOpen_interior
  have hf1O : constTrue ∈ O := mem_interior_iff_mem_nhds.mpr hCmem
  have hclO : closure O ⊆ openGH :=
    (closure_minimal interior_subset hCclosed).trans hCsub
  obtain ⟨m₀, hm₀⟩ := stepA hsplit hO_open hf1O
  have hB : ∀ F : Finset ℕ, ∃ E : Finset ℕ, Disjoint E F ∧
      clopenInd (colVUnion m₀ E) (isClopen_colVUnion m₀ E) ∈ O :=
    fun F => stepB hsplit hO_open F (hm₀ F)
  choose E hE_disj hE_mem using hB
  let fStar : C(ArensFort, Bool) := clopenInd (colV m₀) (isClopen_colV m₀)
  let gC : SpaceC × ArensFort → Bool := fun p =>
    match p.1.val with
    | none => fStar p.2
    | some F => clopenInd (colVUnion m₀ (E F)) (isClopen_colVUnion m₀ (E F)) p.2
  have hgC : Continuous gC := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨x⟩, y⟩
    cases x with
    | none =>
      by_cases hy : y ∈ colV m₀
      · refine continuousAt_of_eq_on_open (isOpen_univ.prod (isClopen_colV m₀).isOpen)
          ⟨trivial, hy⟩ true ?_
        rintro ⟨⟨x'⟩, z⟩ ⟨_, hz⟩
        cases x' with
        | none =>
          change fStar z = true
          rw [clopenInd_eq_true_iff]
          exact hz
        | some F =>
          change clopenInd (colVUnion m₀ (E F)) _ z = true
          rw [clopenInd_eq_true_iff]
          exact Or.inl hz
      · simp only [colV, mem_ofPred_eq, not_forall, not_not] at hy
        rcases hy with ⟨n, rfl⟩
        let W : Set SpaceC := {s : SpaceC | match s.val with | none => True | some F => n ∈ F}
        have hW : IsOpen W := fun _ => ⟨{n}, fun F hsub => hsub (by simp)⟩
        refine continuousAt_of_eq_on_open (hW.prod (isClopen_singleton_pt m₀ n).isOpen)
          ⟨trivial, rfl⟩ false ?_
        rintro ⟨⟨x'⟩, z⟩ ⟨hx', rfl⟩
        cases x' with
        | none =>
          change fStar (ArensFort.pt m₀ n) = false
          rw [clopenInd_eq_false_iff]
          intro hV
          exact hV n rfl
        | some F =>
          change clopenInd (colVUnion m₀ (E F)) _ (ArensFort.pt m₀ n) = false
          rw [clopenInd_eq_false_iff]
          rintro (hV | ⟨k, hkE, hEq⟩)
          · exact hV n rfl
          · cases hEq
            exact Finset.disjoint_left.mp (hE_disj F) hkE hx'
    | some F =>
      let fEF := clopenInd (colVUnion m₀ (E F)) (isClopen_colVUnion m₀ (E F))
      have hsing : IsOpen ({SpaceC.mk (some F)} : Set SpaceC) := fun h => by simp only [
          mem_singleton_iff, SpaceC.mk.injEq, reduceCtorEq] at h
      have hpre : IsOpen (fEF ⁻¹' {fEF y}) := fEF.continuous.isOpen_preimage _ (isOpen_discrete _)
      refine continuousAt_of_eq_on_open (hsing.prod hpre) ⟨rfl, rfl⟩ (fEF y) ?_
      rintro ⟨⟨x'⟩, z⟩ ⟨hx', hz⟩
      cases hx'
      exact hz
  let curC : SpaceC → C(ArensFort, Bool) := fun x =>
    ⟨fun y => gC (x, y),
      hgC.comp ((continuous_const : Continuous fun _ : ArensFort => x).prodMk continuous_id)⟩
  have hcur : @Continuous SpaceC C(ArensFort, Bool) _ t curC := hsplit SpaceC gC hgC
  have hfStar_cl : fStar ∈ @closure C(ArensFort, Bool) t O := by
    rw [@mem_closure_iff C(ArensFort, Bool) t]
    intro Q hQ hfStarQ
    have hpreQ : IsOpen (curC ⁻¹' Q) := hcur.isOpen_preimage Q hQ
    have htop : SpaceC.mk none ∈ curC ⁻¹' Q := by
      have heq : curC ⟨none⟩ = fStar := by ext y; rfl
      rw [mem_preimage, heq]
      exact hfStarQ
    obtain ⟨F₀, hF₀⟩ := hpreQ htop
    have hmem := hF₀ F₀ (Finset.Subset.refl _)
    have heqF : curC ⟨some F₀⟩ =
        clopenInd (colVUnion m₀ (E F₀)) (isClopen_colVUnion m₀ (E F₀)) := by
      ext y; rfl
    rw [mem_preimage, heqF] at hmem
    exact ⟨_, hmem, hE_mem F₀⟩
  have hfStar_GH : fStar ∈ openGH := hclO hfStar_cl
  obtain ⟨n, hn⟩ := hfStar_GH.2.2 m₀
  simp only [mem_ofPred_eq, mem_singleton_iff, fStar, clopenInd_eq_true_iff] at hn
  exact hn n rfl

/-- The standard Isbell topology on `C(ArensFort, Bool)`. -/
abbrev isbellTop : TopologicalSpace C(ArensFort, Bool) :=
  TopologicalSpace.generateFrom
    {S : Set C(ArensFort, Bool) | ∃ (H : Set (Set ArensFort)) (W : Set Bool),
      (∀ U ∈ H, IsOpen U) ∧
      (∀ U ∈ H, ∀ V : Set ArensFort, IsOpen V → U ⊆ V → V ∈ H) ∧
      (∀ 𝒰 : Set (Set ArensFort), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 ∈ H →
        ∃ ℱ : Finset (Set ArensFort),
          (↑ℱ : Set (Set ArensFort)) ⊆ 𝒰 ∧ ⋃₀ (↑ℱ : Set (Set ArensFort)) ∈ H) ∧
      IsOpen W ∧ S = {f : C(ArensFort, Bool) | {y : ArensFort | f y ∈ W} ∈ H}}

lemma isOpen_openGH_isbellTop : @IsOpen C(ArensFort, Bool) isbellTop openGH :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨scottH, {true}, scottH_isOpen, scottH_upward, scottH_cover_compact, isOpen_discrete _, rfl⟩

lemma isSplitting_isbellTop : IsSplitting isbellTop := by
  classical
  intro X _ g hg
  rw [continuous_generateFrom_iff]
  rintro S ⟨H, W, hHopen, hHup, hHcomp, hW, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  let U₀ : Set ArensFort := {y : ArensFort | g (x₀, y) ∈ W}
  have hU₀ : U₀ ∈ H := hx₀
  have hnbhd : ∀ y : U₀, ∃ A : Set X, ∃ B : Set ArensFort,
      IsOpen A ∧ x₀ ∈ A ∧ IsOpen B ∧ y.val ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, g (a, b) ∈ W := by
    intro y
    have hmem : (x₀, y.val) ∈ g ⁻¹' W := y.property
    obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ :=
      isOpen_prod_iff.mp (hg.isOpen_preimage W hW) x₀ y.val hmem
    exact ⟨A, B, hAo, hxA, hBo, hyB, fun a ha b hb => hAB ⟨ha, hb⟩⟩
  choose A B hAo hxA hBo hyB hAB using hnbhd
  let 𝒰 : Set (Set ArensFort) := range B
  have h𝒰open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨y, rfl⟩; exact hBo y
  have hU₀eq : ⋃₀ 𝒰 = U₀ := by
    ext y
    constructor
    · rintro ⟨_, ⟨y', rfl⟩, hyB'⟩
      exact hAB y' x₀ (hxA y') y hyB'
    · intro hy
      exact ⟨B ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hyB ⟨y, hy⟩⟩
  obtain ⟨ℱ, hℱsub, hℱH⟩ := hHcomp 𝒰 h𝒰open (hU₀eq.symm ▸ hU₀)
  have hpick : ∀ U : ℱ, ∃ y : U₀, B y = U.val := fun U => hℱsub U.property
  choose yOf hyOf using hpick
  let Aint : Set X := ⋂ U : ℱ, A (yOf U)
  refine ⟨Aint, ?_, isOpen_iInter_of_finite (fun U => hAo (yOf U)),
    mem_iInter.mpr (fun U => hxA (yOf U))⟩
  intro x hx
  have hsub : ⋃₀ (↑ℱ : Set (Set ArensFort)) ⊆ {y : ArensFort | g (x, y) ∈ W} := by
    rintro y ⟨U, hUmem, hyU⟩
    have hxA' : x ∈ A (yOf ⟨U, hUmem⟩) := mem_iInter.mp hx ⟨U, hUmem⟩
    have hyB' : y ∈ B (yOf ⟨U, hUmem⟩) := by rwa [hyOf ⟨U, hUmem⟩]
    exact hAB (yOf ⟨U, hUmem⟩) x hxA' y hyB'
  have hUxOpen : IsOpen {y : ArensFort | g (x, y) ∈ W} :=
    (hg.comp ((continuous_const : Continuous fun _ : ArensFort => x).prodMk
      continuous_id)).isOpen_preimage W hW
  exact hHup _ hℱH _ hUxOpen hsub

/-- The greatest splitting topology on `C(ArensFort, Bool)`. -/
abbrev greatestSplittingTop : TopologicalSpace C(ArensFort, Bool) :=
  sInf {t : TopologicalSpace C(ArensFort, Bool) | IsSplitting t}

lemma isSplitting_greatestSplittingTop : IsSplitting greatestSplittingTop := by
  intro X _ g hg
  rw [continuous_sInf_rng]
  intro t ht
  exact ht X g hg

lemma isOpen_openGH_greatestSplittingTop :
    @IsOpen C(ArensFort, Bool) greatestSplittingTop openGH := by
  have hle : greatestSplittingTop ≤ isbellTop := sInf_le isSplitting_isbellTop
  exact hle openGH isOpen_openGH_isbellTop

/-- Disproof of `CpTheoryAndFunctionSpaces.GreatestSplittingTopologyRegular` (TBE-OP-3110). -/
theorem disproved : ¬ GreatestSplittingTopologyRegular := by
  intro h
  exact not_regular_of_isSplitting_of_isOpen_openGH greatestSplittingTop
    isSplitting_greatestSplittingTop isOpen_openGH_greatestSplittingTop
    (h ArensFort Bool inferInstance)

end TopologyByExample.OpenProblems.Solutions.TbeOp3110

end
end _Consolidated_006

-- Source: TbeOp3505/OnePointLindelof.lean
section _Consolidated_007

/-!
# TBE-OP-2722: A Tychonoff `ℝ`-harmonic space that is not locally compact

We prove `CpTheoryAndFunctionSpaces.TychonoffRHarmonicNotLocallyCompact`
(Open Problems in Topology II, Ch. 3, Problem 13, p. 20): there exists a Tychonoff space `Y`
that is not locally compact, yet the compact-open, Isbell, and greatest splitting topologies on
`C(Y, ℝ)` all coincide.

## Construction

Let `A := ℕ → Bool` (uncountable) and `Y := Option A`, where every `some a` is isolated and a
neighborhood of `none` is any set containing `none` with countable complement in `A` (the
one-point Lindelöfization of the uncountable discrete space `A`).

1. **Tychonoff (`T35Space Y`):** Every `some a` and every open neighborhood of `none` is clopen,
   so `Y` is zero-dimensional `T₁`, hence Tychonoff.
2. **Every compact subset of `Y` is finite (`¬ LocallyCompactSpace Y`):** An infinite subset
   contains a sequence `some (s n)` that can be covered by `{some (s n)}` together with the open
   neighborhood `Y \ {some (s n) | n ∈ ℕ}` of `none`, admitting no finite subcover. Hence no open
   neighborhood of `none` has compact closure, so `Y` is not locally compact.
3. **Coincidence of topologies (`compactOpen = tIsbell = tSplit`):**
   - `tIsbell ≤ compactOpen` holds generally (each compact `K` induces a Scott-open family).
   - `tSplit ≤ tIsbell` holds generally (`tIsbell` is a splitting topology).
   - `compactOpen ≤ tPointwise` holds generally (every singleton is compact).
   - `tPointwise ≤ tSplit`: Every `f ∈ C(Y, ℝ)` has countable support
     `supp f = {a | f (some a) ≠ f none}`. For any countable `C ⊆ A`, evaluation on
     `Z_C = {f | supp f ⊆ C}` (with the pointwise topology) is jointly continuous, so the
     inclusion `Z_C → (C(Y, ℝ), tSplit)` is continuous. If a `tSplit`-open set `O ∋ f₀` failed to
     contain any pointwise neighborhood of `f₀`, closing `supp f₀` under chosen counterexamples
     yields a countable `C_ω` whose `Z_{C_ω}` contradicts continuity of the inclusion at `f₀`.

This formalization was generated with Gemini 4 Neon in Antigravity and submitted by
Evgenii Pavlov. Codex prepared the submission.
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3505.OnePointLindelof

open TopologyByExample.OpenProblems TopologyByExample.OpenProblems.CpTheoryAndFunctionSpaces
open Set Filter Topology TopologicalSpace

/-- Uncountable index set `A := ℕ → Bool`. -/
abbrev Idx : Type := ℕ → Bool

lemma not_countable_idx : ¬ Countable Idx := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat Idx
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have hfn : f n n = !(f n n) := congrFun hn n
  cases hval : f n n <;> simp [hval] at hfn

/-- Underlying type of the one-point Lindelöfization `L(A)` of discrete `A = ℕ → Bool`. -/
structure LindelofSpace where
  /-- `none` is the non-isolated point `∞`; `some a` is an isolated point. -/
  val : Option Idx

/-- The one-point Lindelöfization topology on `LindelofSpace`. -/
instance : TopologicalSpace LindelofSpace where
  IsOpen U := ⟨none⟩ ∈ U → {a : Idx | ⟨some a⟩ ∉ U}.Countable
  isOpen_univ _ := by simp only [mem_univ, not_true_eq_false, ofPred_false, countable_empty]
  isOpen_inter s t hs ht hmem := by
    have hsub : {a : Idx | ⟨some a⟩ ∉ s ∩ t} =
        {a : Idx | ⟨some a⟩ ∉ s} ∪ {a : Idx | ⟨some a⟩ ∉ t} := by
      ext a
      exact not_and_or
    rw [hsub]
    exact (hs hmem.1).union (ht hmem.2)
  isOpen_sUnion S hS hmem := by
    obtain ⟨U, hUS, hUmem⟩ := mem_sUnion.mp hmem
    refine (hS U hUS hUmem).mono ?_
    intro a ha hmemU
    exact ha (mem_sUnion.mpr ⟨U, hUS, hmemU⟩)

lemma isOpen_iff_lindelof {U : Set LindelofSpace} :
    IsOpen U ↔ (⟨none⟩ ∈ U → {a : Idx | ⟨some a⟩ ∉ U}.Countable) := Iff.rfl

lemma isOpen_singleton_some (a : Idx) : IsOpen ({⟨some a⟩} : Set LindelofSpace) := by
  intro h
  cases h

lemma isClosed_singleton_lindelof (y : LindelofSpace) : IsClosed ({y} : Set LindelofSpace) := by
  rw [← isOpen_compl_iff, isOpen_iff_lindelof]
  intro h
  rcases y with ⟨_ | a⟩
  · exact False.elim (h rfl)
  · have heq : {b : Idx | ⟨some b⟩ ∉ ({⟨some a⟩}ᶜ : Set LindelofSpace)} = {a} := by
      ext b
      simp only [mem_compl_iff, mem_singleton_iff, LindelofSpace.mk.injEq, Option.some.injEq,
          not_not, ofPred_eq_eq_singleton]
    rw [heq]
    exact countable_singleton a

lemma isClopen_of_mem_none {U : Set LindelofSpace} (hU : IsOpen U) (hmem : ⟨none⟩ ∈ U) :
    IsClopen U := by
  refine ⟨?_, hU⟩
  rw [← isOpen_compl_iff, isOpen_iff_lindelof]
  intro h
  exact False.elim (h hmem)

instance : T1Space LindelofSpace := ⟨isClosed_singleton_lindelof⟩

instance : CompletelyRegularSpace LindelofSpace where
  completely_regular x K hKc hxK := by
    classical
    obtain ⟨V, hVclopen, hxV, hdisj⟩ :
        ∃ V : Set LindelofSpace, IsClopen V ∧ x ∈ V ∧ Disjoint V K := by
      rcases x with ⟨_ | a⟩
      · exact ⟨Kᶜ, isClopen_of_mem_none hKc.isOpen_compl hxK, hxK, disjoint_compl_left⟩
      · exact ⟨{⟨some a⟩}, ⟨isClosed_singleton_lindelof _, isOpen_singleton_some a⟩,
          rfl, disjoint_singleton_left.mpr hxK⟩
    refine ⟨fun y ↦ if y ∈ V then (0 : unitInterval) else 1, ?_, by simp only [hxV, ↓reduceIte], ?_⟩
    · rw [continuous_def]
      intro s _
      by_cases h0 : (0 : unitInterval) ∈ s <;> by_cases h1 : (1 : unitInterval) ∈ s
      · have : (fun y ↦ if y ∈ V then (0 : unitInterval) else 1) ⁻¹' s = univ := by
          ext y; by_cases hy : y ∈ V <;> simp [hy, h0, h1]
        rw [this]; exact isOpen_univ
      · have : (fun y ↦ if y ∈ V then (0 : unitInterval) else 1) ⁻¹' s = V := by
          ext y; by_cases hy : y ∈ V <;> simp [hy, h0, h1]
        rw [this]; exact hVclopen.2
      · have : (fun y ↦ if y ∈ V then (0 : unitInterval) else 1) ⁻¹' s = Vᶜ := by
          ext y; by_cases hy : y ∈ V <;> simp [hy, h0, h1]
        rw [this]; exact hVclopen.1.isOpen_compl
      · have : (fun y ↦ if y ∈ V then (0 : unitInterval) else 1) ⁻¹' s = ∅ := by
          ext y; by_cases hy : y ∈ V <;> simp [hy, h0, h1]
        rw [this]; exact isOpen_empty
    · intro y hyK
      have hyV : y ∉ V := Set.disjoint_right.mp hdisj hyK
      simp only [hyV, ↓reduceIte, Pi.one_apply]

instance : T35Space LindelofSpace := ⟨⟩

/-- Every compact subset of `LindelofSpace` is finite. -/
lemma isFinite_of_isCompact {K : Set LindelofSpace} (hK : IsCompact K) : K.Finite := by
  by_contra hinf
  have hsub_inf : {a : Idx | ⟨some a⟩ ∈ K}.Infinite := by
    intro hfin
    apply hinf
    have hKsub : K ⊆ insert ⟨none⟩ ((fun a : Idx ↦ (⟨some a⟩ : LindelofSpace)) ''
        {a : Idx | ⟨some a⟩ ∈ K}) := by
      rintro ⟨_ | a⟩ hy
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨a, hy, rfl⟩
    exact ((hfin.image _).insert _).subset hKsub
  let e := hsub_inf.natEmbedding
  let s : ℕ → Idx := fun n ↦ (e n).val
  have hs_inj : Function.Injective s := Subtype.val_injective.comp e.injective
  have hs_mem : ∀ n, (⟨some (s n)⟩ : LindelofSpace) ∈ K := fun n ↦ (e n).property
  let U : Option ℕ → Set LindelofSpace
    | none => {y | ∀ n : ℕ, y ≠ ⟨some (s n)⟩}
    | some n => {⟨some (s n)⟩}
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | n)
    · rw [isOpen_iff_lindelof]
      intro _
      have hsub : {a : Idx | ⟨some a⟩ ∉ U none} ⊆ range s := by
        intro a ha
        simp only [U, mem_ofPred_eq, not_forall, not_not] at ha
        obtain ⟨n, hn⟩ := ha
        exact ⟨n, (Option.some.inj (congrArg LindelofSpace.val hn)).symm⟩
      exact (countable_range s).mono hsub
    · exact isOpen_singleton_some (s n)
  have hcov : K ⊆ ⋃ i, U i := by
    intro y _
    by_cases h : ∃ n, y = ⟨some (s n)⟩
    · obtain ⟨n, rfl⟩ := h
      exact mem_iUnion.mpr ⟨some n, rfl⟩
    · push Not at h
      exact mem_iUnion.mpr ⟨none, h⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  let valOpt : Option ℕ → ℕ
    | none => 0
    | some n => n
  let N : ℕ := t.sup valOpt + 1
  have hNmem : (⟨some (s N)⟩ : LindelofSpace) ∈ K := hs_mem N
  obtain ⟨i, hit, hiN⟩ := mem_iUnion₂.mp (ht hNmem)
  rcases i with _ | n
  · exact hiN N rfl
  · have hsn : s N = s n := Option.some.inj (congrArg LindelofSpace.val hiN)
    have hEq : N = n := hs_inj hsn
    have hn_le : n ≤ t.sup valOpt := Finset.le_sup (f := valOpt) hit
    omega

/-- `LindelofSpace` is not locally compact. -/
lemma not_locallyCompactSpace : ¬ LocallyCompactSpace LindelofSpace := by
  intro hlc
  obtain ⟨K, hKcomp, hKmem⟩ := exists_compact_mem_nhds (⟨none⟩ : LindelofSpace)
  obtain ⟨U, hUK, hUo, hUmem⟩ := mem_nhds_iff.mp hKmem
  have hUfin : U.Finite := (isFinite_of_isCompact hKcomp).subset hUK
  have hcompl : {a : Idx | ⟨some a⟩ ∉ U}.Countable := hUo hUmem
  have hin : {a : Idx | ⟨some a⟩ ∈ U}.Countable := by
    have hinj : Function.Injective (fun a : Idx ↦ (⟨some a⟩ : LindelofSpace)) :=
      fun _ _ h ↦ Option.some.inj (congrArg LindelofSpace.val h)
    exact (hUfin.preimage hinj.injOn).countable
  have huniv : (univ : Set Idx).Countable := by
    have heq : (univ : Set Idx) = {a : Idx | ⟨some a⟩ ∈ U} ∪ {a : Idx | ⟨some a⟩ ∉ U} := by
      ext a; simp only [mem_univ, mem_union, mem_ofPred_eq, em]
    rw [heq]
    exact hin.union hcompl
  exact not_countable_idx (countable_univ_iff.mp huniv)

/-- The greatest splitting topology on `C(LindelofSpace, ℝ)`. -/
abbrev tSplit : TopologicalSpace C(LindelofSpace, ℝ) :=
  sInf {t : TopologicalSpace C(LindelofSpace, ℝ) |
    ∀ (X : Type) [TopologicalSpace X] (g : X × LindelofSpace → ℝ) (hg : Continuous g),
      @Continuous X C(LindelofSpace, ℝ) _ t
        (fun x ↦ ⟨fun y ↦ g (x, y),
          hg.comp ((continuous_const : Continuous fun _ : LindelofSpace ↦ x).prodMk
            continuous_id)⟩)}

/-- The Isbell topology on `C(LindelofSpace, ℝ)`. -/
abbrev tIsbell : TopologicalSpace C(LindelofSpace, ℝ) :=
  TopologicalSpace.generateFrom
    {S : Set C(LindelofSpace, ℝ) | ∃ (H : Set (Set LindelofSpace)) (W : Set ℝ),
      (∀ U ∈ H, IsOpen U) ∧
      (∀ U ∈ H, ∀ V : Set LindelofSpace, IsOpen V → U ⊆ V → V ∈ H) ∧
      (∀ 𝒰 : Set (Set LindelofSpace), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 ∈ H →
        ∃ ℱ : Finset (Set LindelofSpace),
          (↑ℱ : Set (Set LindelofSpace)) ⊆ 𝒰 ∧ ⋃₀ (↑ℱ : Set (Set LindelofSpace)) ∈ H) ∧
      IsOpen W ∧ S = {f : C(LindelofSpace, ℝ) | {y : LindelofSpace | f y ∈ W} ∈ H}}

/-- The topology of pointwise convergence on `C(LindelofSpace, ℝ)`. -/
abbrev tPointwise : TopologicalSpace C(LindelofSpace, ℝ) :=
  TopologicalSpace.induced (fun f : C(LindelofSpace, ℝ) ↦ (f : LindelofSpace → ℝ))
    Pi.topologicalSpace

/-- `tIsbell` is finer than `ContinuousMap.compactOpen`. -/
lemma tIsbell_le_compactOpen : tIsbell ≤ ContinuousMap.compactOpen := by
  rw [ContinuousMap.compactOpen, le_generateFrom_iff_subset_isOpen]
  rintro S ⟨K, hK, W, hW, rfl⟩
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨{U : Set LindelofSpace | IsOpen U ∧ K ⊆ U}, W,
    fun _ h ↦ h.1, fun _ h V hVo hsub ↦ ⟨hVo, h.2.trans hsub⟩, ?_, hW, ?_⟩
  · intro 𝒰 h𝒰 hcov
    obtain ⟨t, htSub, htFin, htCov⟩ := hK.elim_finite_subcover_image
      (fun U hU ↦ h𝒰 U hU) (by simpa only [sUnion_eq_biUnion] using hcov.2)
    refine ⟨htFin.toFinset, ?_, isOpen_sUnion fun U hU ↦ h𝒰 U (htSub (htFin.mem_toFinset.mp hU)),
      ?_⟩
    · intro U hU
      exact htSub (htFin.mem_toFinset.mp hU)
    · intro x hx
      obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (htCov hx)
      exact mem_sUnion.mpr ⟨U, Finset.mem_coe.mpr (htFin.mem_toFinset.mpr hUt), hxU⟩
  · ext f
    simp only [mem_ofPred_eq, MapsTo]
    exact ⟨fun hf ↦ ⟨hW.preimage f.continuous, hf⟩, fun hf ↦ hf.2⟩

/-- `tIsbell` is a splitting topology, so `tSplit ≤ tIsbell`. -/
lemma tSplit_le_tIsbell : tSplit ≤ tIsbell := by
  apply sInf_le
  intro X _ g hg
  rw [tIsbell, continuous_generateFrom_iff]
  rintro S ⟨H, W, _, hHup, hHscott, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  let U₀ : Set LindelofSpace := {y | g (x₀, y) ∈ W}
  have hU₀H : U₀ ∈ H := hx₀
  have hloc : ∀ y ∈ U₀, ∃ A : Set X, ∃ B : Set LindelofSpace,
      IsOpen A ∧ x₀ ∈ A ∧ IsOpen B ∧ y ∈ B ∧ A ×ˢ B ⊆ g ⁻¹' W := by
    intro y hy
    have hmem : g ⁻¹' W ∈ 𝓝 (x₀, y) := (hW.preimage hg).mem_nhds hy
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨A', hA', B', hB', hAB⟩ := hmem
    obtain ⟨A, hAA', hAo, hxA⟩ := mem_nhds_iff.mp hA'
    obtain ⟨B, hBB', hBo, hyB⟩ := mem_nhds_iff.mp hB'
    exact ⟨A, B, hAo, hxA, hBo, hyB, (prod_mono hAA' hBB').trans hAB⟩
  choose A B hAo hxA hBo hyB hAB using hloc
  let 𝒰 : Set (Set LindelofSpace) := {S' | ∃ y, ∃ hy : y ∈ U₀, S' = B y hy}
  have h𝒰o : ∀ S' ∈ 𝒰, IsOpen S' := by
    rintro S' ⟨y, hy, rfl⟩
    exact hBo y hy
  have hU₀sub : U₀ ⊆ ⋃₀ 𝒰 := fun y hy ↦ mem_sUnion.mpr ⟨B y hy, ⟨y, hy, rfl⟩, hyB y hy⟩
  have hUnionH : ⋃₀ 𝒰 ∈ H := hHup U₀ hU₀H (⋃₀ 𝒰) (isOpen_sUnion h𝒰o) hU₀sub
  obtain ⟨ℱ, hℱsub, hℱH⟩ := hHscott 𝒰 h𝒰o hUnionH
  have hpick : ∀ S' ∈ ℱ, ∃ y, ∃ hy : y ∈ U₀, S' = B y hy := fun S' hS' ↦ hℱsub hS'
  choose yF hyF hBF using hpick
  classical
  let A' : Set LindelofSpace → Set X := fun S' ↦
    if h : S' ∈ ℱ then A (yF S' h) (hyF S' h) else univ
  let A_fin : Set X := ⋂ S' ∈ ℱ, A' S'
  have hA_open : IsOpen A_fin := isOpen_biInter_finset fun S' hS' ↦ by
    simp only [A', hS', ↓reduceDIte]
    exact hAo (yF S' hS') (hyF S' hS')
  have hx₀A : x₀ ∈ A_fin := mem_iInter₂.mpr fun S' hS' ↦ by
    simp only [A', hS', ↓reduceDIte]
    exact hxA (yF S' hS') (hyF S' hS')
  refine Filter.mem_of_superset (hA_open.mem_nhds hx₀A) ?_
  intro x hx
  change {y | g (x, y) ∈ W} ∈ H
  have hopen : IsOpen {y | g (x, y) ∈ W} :=
    hW.preimage (hg.comp ((continuous_const : Continuous fun _ : LindelofSpace ↦ x).prodMk
      continuous_id))
  refine hHup (⋃₀ (↑ℱ : Set (Set LindelofSpace))) hℱH _ hopen ?_
  intro y hy
  obtain ⟨S', hS', hyS'⟩ := mem_sUnion.mp hy
  have hS'mem : S' ∈ ℱ := Finset.mem_coe.mp hS'
  have hxA' : x ∈ A (yF S' hS'mem) (hyF S' hS'mem) := by
    have := mem_iInter₂.mp hx S' hS'mem
    simpa only [A', hS'mem, ↓reduceDIte] using this
  have hyB' : y ∈ B (yF S' hS'mem) (hyF S' hS'mem) := hBF S' hS'mem ▸ hyS'
  exact hAB (yF S' hS'mem) (hyF S' hS'mem) ⟨hxA', hyB'⟩

/-- `tSplit` is itself a splitting topology. -/
lemma continuous_curry_tSplit {X : Type} [TopologicalSpace X] {g : X × LindelofSpace → ℝ}
    (hg : Continuous g) :
    @Continuous X C(LindelofSpace, ℝ) _ tSplit
      (fun x ↦ ⟨fun y ↦ g (x, y),
        hg.comp ((continuous_const : Continuous fun _ : LindelofSpace ↦ x).prodMk
          continuous_id)⟩) := by
  rw [tSplit, continuous_sInf_rng]
  intro t ht
  exact ht X g hg

/-- `ContinuousMap.compactOpen` is finer than `tPointwise`. -/
lemma compactOpen_le_tPointwise : ContinuousMap.compactOpen ≤ tPointwise := by
  rw [← continuous_iff_le_induced, continuous_pi_iff]
  intro y
  rw [continuous_def]
  intro W hW
  have heq : (fun f : C(LindelofSpace, ℝ) ↦ f y) ⁻¹' W =
      {f : C(LindelofSpace, ℝ) | MapsTo (⇑f) {y} W} := by
    ext f
    simp only [mem_preimage, MapsTo, mem_singleton_iff, forall_eq, mem_ofPred_eq]
  rw [heq]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hW

/-- Support of `f : C(LindelofSpace, ℝ)`: points `a : Idx` where `f (some a) ≠ f none`. -/
def supp (f : C(LindelofSpace, ℝ)) : Set Idx :=
  {a : Idx | f ⟨some a⟩ ≠ f ⟨none⟩}

/-- Every continuous real-valued function on `LindelofSpace` has countable support. -/
lemma countable_supp (f : C(LindelofSpace, ℝ)) : (supp f).Countable := by
  have hsub : supp f ⊆ ⋃ n : ℕ, {a : Idx | ⟨some a⟩ ∉
      f ⁻¹' Metric.ball (f ⟨none⟩) (1 / ((n : ℝ) + 1))} := by
    intro a ha
    have hpos : 0 < dist (f ⟨some a⟩) (f ⟨none⟩) := dist_pos.mpr ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, not_lt]
    exact le_of_lt hn
  refine (countable_iUnion fun n ↦ ?_).mono hsub
  have hUo : IsOpen (f ⁻¹' Metric.ball (f ⟨none⟩) (1 / ((n : ℝ) + 1))) :=
    Metric.isOpen_ball.preimage f.continuous
  exact hUo (Metric.mem_ball_self (by positivity))

/-- Evaluation on `Z_C = {f | supp f ⊆ C}` (with the pointwise subspace topology) is jointly
continuous whenever `C` is countable. -/
lemma continuous_eval_on_sub {C : Set Idx} (hC : C.Countable) :
    @Continuous ({f : C(LindelofSpace, ℝ) // supp f ⊆ C} × LindelofSpace) ℝ
      (@instTopologicalSpaceProd _ _
        (TopologicalSpace.induced Subtype.val tPointwise) inferInstance) _
      (fun p ↦ p.1.val p.2) := by
  let tSub : TopologicalSpace {f : C(LindelofSpace, ℝ) // supp f ⊆ C} :=
    TopologicalSpace.induced Subtype.val tPointwise
  have hsub_eval : ∀ z : LindelofSpace,
      @Continuous {f : C(LindelofSpace, ℝ) // supp f ⊆ C} ℝ tSub _ (fun g ↦ g.val z) := fun z ↦ by
    have h1 : @Continuous {f : C(LindelofSpace, ℝ) // supp f ⊆ C} C(LindelofSpace, ℝ)
        tSub tPointwise Subtype.val := continuous_induced_dom
    have h2 : @Continuous C(LindelofSpace, ℝ) (LindelofSpace → ℝ)
        tPointwise Pi.topologicalSpace (fun f ↦ (f : LindelofSpace → ℝ)) := continuous_induced_dom
    exact @Continuous.comp _ _ _ tSub Pi.topologicalSpace _ _ _ (continuous_apply z)
      (@Continuous.comp _ _ _ tSub tPointwise Pi.topologicalSpace _ _ h2 h1)
  rw [@continuous_iff_continuousAt _ _ (@instTopologicalSpaceProd _ _ tSub inferInstance) _]
  rintro ⟨f, y⟩
  change Tendsto (fun p : {f : C(LindelofSpace, ℝ) // supp f ⊆ C} × LindelofSpace ↦ p.1.val p.2)
    (@nhds _ (@instTopologicalSpaceProd _ _ tSub inferInstance) (f, y)) (𝓝 (f.val y))
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases y with ⟨_ | a⟩
  · let V : Set LindelofSpace := {z | ∀ a ∈ C, z ≠ ⟨some a⟩}
    have hVo : IsOpen V := by
      rw [isOpen_iff_lindelof]
      intro _
      have hsub : {a : Idx | ⟨some a⟩ ∉ V} ⊆ C := by
        intro a ha
        simp only [V, mem_ofPred_eq, not_forall, not_not] at ha
        obtain ⟨b, hbC, hba⟩ := ha
        have heq : a = b := Option.some.inj (congrArg LindelofSpace.val hba)
        exact heq ▸ hbC
      exact hC.mono hsub
    have hVmem : (⟨none⟩ : LindelofSpace) ∈ V := fun _ _ h ↦ by cases h
    let U : Set {g : C(LindelofSpace, ℝ) // supp g ⊆ C} :=
      {g | dist (g.val ⟨none⟩) (f.val ⟨none⟩) < ε}
    have hUo : @IsOpen _ tSub U :=
      (hsub_eval ⟨none⟩).isOpen_preimage _ (Metric.isOpen_ball (x := f.val ⟨none⟩) (ε := ε))
    have hUmem : f ∈ U := by
      change dist (f.val ⟨none⟩) (f.val ⟨none⟩) < ε
      simpa only [dist_self, gt_iff_lt] using hε
    rw [Filter.Eventually, @nhds_prod_eq _ _ tSub inferInstance]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (@IsOpen.mem_nhds _ tSub f U hUo hUmem) (hVo.mem_nhds hVmem)) ?_
    rintro ⟨g, z⟩ ⟨hgU, hzV⟩
    change dist (g.val z) (f.val ⟨none⟩) < ε
    rcases z with ⟨_ | a⟩
    · exact hgU
    · have haC : a ∉ C := fun ha ↦ hzV a ha rfl
      have hga : g.val ⟨some a⟩ = g.val ⟨none⟩ := by
        by_contra hne
        exact haC (g.property hne)
      rw [hga]
      exact hgU
  · let U : Set {g : C(LindelofSpace, ℝ) // supp g ⊆ C} :=
      {g | dist (g.val ⟨some a⟩) (f.val ⟨some a⟩) < ε}
    have hUo : @IsOpen _ tSub U :=
      (hsub_eval ⟨some a⟩).isOpen_preimage _ (Metric.isOpen_ball (x := f.val ⟨some a⟩) (ε := ε))
    have hUmem : f ∈ U := by
      change dist (f.val ⟨some a⟩) (f.val ⟨some a⟩) < ε
      simpa only [dist_self, gt_iff_lt] using hε
    rw [Filter.Eventually, @nhds_prod_eq _ _ tSub inferInstance]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (@IsOpen.mem_nhds _ tSub f U hUo hUmem)
        ((isOpen_singleton_some a).mem_nhds rfl)) ?_
    rintro ⟨g, z⟩ ⟨hgU, hz⟩
    change dist (g.val z) (f.val ⟨some a⟩) < ε
    have hzeq : z = ⟨some a⟩ := hz
    rw [hzeq]
    exact hgU

/-- For any countable `C ⊆ Idx`, the inclusion `Z_C → (C(Y, ℝ), tSplit)` is continuous. -/
lemma continuous_subtype_val_tSplit {C : Set Idx} (hC : C.Countable) :
    @Continuous {f : C(LindelofSpace, ℝ) // supp f ⊆ C} C(LindelofSpace, ℝ)
      (TopologicalSpace.induced Subtype.val tPointwise) tSplit Subtype.val := by
  have h := @continuous_curry_tSplit {f : C(LindelofSpace, ℝ) // supp f ⊆ C}
    (TopologicalSpace.induced Subtype.val tPointwise) (fun p ↦ p.1.val p.2)
    (continuous_eval_on_sub hC)
  convert h using 1

/-- Every `tSplit`-open set is `tPointwise`-open (`tPointwise ≤ tSplit`). -/
lemma tPointwise_le_tSplit : tPointwise ≤ tSplit := by
  intro O hO
  rw [@isOpen_iff_mem_nhds _ tPointwise]
  intro f₀ hf₀
  by_contra hnot
  have hpt_eval : ∀ z : LindelofSpace,
      @Continuous C(LindelofSpace, ℝ) ℝ tPointwise _ (fun f ↦ f z) := fun z ↦
    @Continuous.comp _ _ _ tPointwise Pi.topologicalSpace _ _ _ (continuous_apply z)
      (@continuous_induced_dom _ _ (fun f : C(LindelofSpace, ℝ) ↦ (f : LindelofSpace → ℝ))
        Pi.topologicalSpace)
  have hbad_exists : ∀ (S : Finset Idx) (n : ℕ), ∃ g : C(LindelofSpace, ℝ),
      g ∉ O ∧ dist (g ⟨none⟩) (f₀ ⟨none⟩) < 1 / ((n : ℝ) + 1) ∧
      ∀ a ∈ S, dist (g ⟨some a⟩) (f₀ ⟨some a⟩) < 1 / ((n : ℝ) + 1) := by
    intro S n
    by_contra hnone
    push Not at hnone
    apply hnot
    let V : Set C(LindelofSpace, ℝ) :=
      {g | dist (g ⟨none⟩) (f₀ ⟨none⟩) < 1 / ((n : ℝ) + 1)} ∩
      ⋂ a ∈ S, {g | dist (g ⟨some a⟩) (f₀ ⟨some a⟩) < 1 / ((n : ℝ) + 1)}
    have hVo : @IsOpen _ tPointwise V := by
      have h1 : @IsOpen _ tPointwise {g : C(LindelofSpace, ℝ) |
          dist (g ⟨none⟩) (f₀ ⟨none⟩) < 1 / ((n : ℝ) + 1)} :=
        @Continuous.isOpen_preimage _ _ tPointwise _ _ (hpt_eval ⟨none⟩) _
          (Metric.isOpen_ball (x := f₀ ⟨none⟩) (ε := 1 / ((n : ℝ) + 1)))
      have h2 : @IsOpen _ tPointwise (⋂ a ∈ S, {g : C(LindelofSpace, ℝ) |
          dist (g ⟨some a⟩) (f₀ ⟨some a⟩) < 1 / ((n : ℝ) + 1)}) :=
        @isOpen_biInter_finset C(LindelofSpace, ℝ) Idx tPointwise S _ fun a _ ↦
          @Continuous.isOpen_preimage _ _ tPointwise _ _ (hpt_eval ⟨some a⟩) _
            (Metric.isOpen_ball (x := f₀ ⟨some a⟩) (ε := 1 / ((n : ℝ) + 1)))
      exact @IsOpen.inter _ tPointwise _ _ h1 h2
    have hf₀V : f₀ ∈ V := by
      refine ⟨by simpa using (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), ?_⟩
      refine mem_iInter₂.mpr fun a _ ↦ ?_
      simpa only [one_div, mem_ofPred_eq, dist_self,
          inv_pos] using (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    refine Filter.mem_of_superset (@IsOpen.mem_nhds _ tPointwise f₀ V hVo hf₀V) ?_
    intro g hgV
    by_contra hgO
    obtain ⟨a, haS, hage⟩ := hnone g hgO hgV.1
    exact not_lt_of_ge hage (mem_iInter₂.mp hgV.2 a haS)
  choose bad hbadO hbad_none hbad_some using hbad_exists
  let step : Set Idx → Set Idx := fun C ↦
    C ∪ ⋃ (S : Finset C) (n : ℕ), supp (bad (S.map ⟨Subtype.val, Subtype.val_injective⟩) n)
  let Cseq : ℕ → Set Idx := Nat.rec (supp f₀) (fun _ C ↦ step C)
  have hCcount : ∀ k, (Cseq k).Countable := by
    intro k
    induction k with
    | zero => exact countable_supp f₀
    | succ k ih =>
      have : Countable ↥(Cseq k) := ih.to_subtype
      exact ih.union (countable_iUnion fun S ↦ countable_iUnion fun n ↦ countable_supp _)
  have hCmono : Monotone Cseq := monotone_nat_of_le_succ fun k ↦ subset_union_left
  let Cω : Set Idx := ⋃ k : ℕ, Cseq k
  have hCω_count : Cω.Countable := countable_iUnion hCcount
  let tSub : TopologicalSpace {f : C(LindelofSpace, ℝ) // supp f ⊆ Cω} :=
    TopologicalSpace.induced Subtype.val tPointwise
  have hcont := continuous_subtype_val_tSplit hCω_count
  have hpre_open : @IsOpen _ tSub
      ((Subtype.val : {f : C(LindelofSpace, ℝ) // supp f ⊆ Cω} → _) ⁻¹' O) :=
    @Continuous.isOpen_preimage _ _ tSub tSplit _ hcont O hO
  let f₀sub : {f : C(LindelofSpace, ℝ) // supp f ⊆ Cω} :=
    ⟨f₀, subset_iUnion_of_subset 0 Subset.rfl⟩
  have hnhds : (Subtype.val : {f : C(LindelofSpace, ℝ) // supp f ⊆ Cω} → _) ⁻¹' O ∈
      @nhds _ tSub f₀sub := @IsOpen.mem_nhds _ tSub f₀sub _ hpre_open hf₀
  rw [@nhds_induced _ _ tPointwise Subtype.val,
      @nhds_induced _ _ Pi.topologicalSpace (fun f : C(LindelofSpace, ℝ) ↦ (f : LindelofSpace → ℝ)),
      Filter.comap_comap, Filter.mem_comap] at hnhds
  obtain ⟨W, hWnhds, hWsub⟩ := hnhds
  rw [nhds_pi, Filter.mem_pi] at hWnhds
  obtain ⟨F, hFfin, U, hU, hFU⟩ := hWnhds
  have hFball : ∀ y ∈ F, ∃ m : ℕ, Metric.ball (f₀ y) (1 / ((m : ℝ) + 1)) ⊆ U y := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU y)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨m, (Metric.ball_subset_ball (le_of_lt hm)).trans hball⟩
  choose mF hmF using hFball
  let Ffin : Finset LindelofSpace := hFfin.toFinset
  let N : ℕ := Ffin.attach.sup (fun y ↦ mF y.val (hFfin.mem_toFinset.mp y.property))
  classical
  let S : Finset Idx := Ffin.biUnion fun y ↦
    match y with
    | ⟨none⟩ => ∅
    | ⟨some a⟩ => if a ∈ Cω then {a} else ∅
  have hSsub : ∀ a ∈ S, a ∈ Cω := by
    intro a ha
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp ha
    rcases y with ⟨_ | b⟩
    · simp only [Finset.notMem_empty] at hy
    · by_cases hb : b ∈ Cω
      · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hy
        exact hy ▸ hb
      · simp only [hb, ↓reduceIte, Finset.notMem_empty] at hy
  have hSk : ∃ k : ℕ, ∀ a ∈ S, a ∈ Cseq k := by
    choose kA hkA using fun a (ha : a ∈ S) ↦ mem_iUnion.mp (hSsub a ha)
    refine ⟨S.attach.sup (fun a ↦ kA a.val a.property), fun a ha ↦ ?_⟩
    exact hCmono (Finset.le_sup (f := fun x : {x // x ∈ S} ↦ kA x.val x.property)
      (Finset.mem_attach S ⟨a, ha⟩)) (hkA a ha)
  obtain ⟨k, hk⟩ := hSk
  let Ssub : Finset ↥(Cseq k) := S.attach.map
    ⟨fun a : {x // x ∈ S} ↦ ⟨a.val, hk a.val a.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(Cseq k) → Idx) h)⟩
  have hSmap : Ssub.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    ext a
    simp only [Ssub, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨c, _, ⟨b, hbS, hEq⟩, rfl⟩
      have hbc : b = c := congrArg Subtype.val hEq
      exact hbc ▸ hbS
    · intro haS
      exact ⟨a, hk a haS, ⟨a, haS, rfl⟩, rfl⟩
  let g : C(LindelofSpace, ℝ) := bad S N
  have hgsupp : supp g ⊆ Cω := by
    refine Subset.trans ?_ (subset_iUnion_of_subset (k + 1) Subset.rfl)
    refine Subset.trans ?_ subset_union_right
    refine subset_iUnion_of_subset Ssub (subset_iUnion_of_subset N ?_)
    rw [hSmap]
  have hgW : (g : LindelofSpace → ℝ) ∈ W := by
    apply hFU
    intro y hyF
    have hyFin : y ∈ Ffin := hFfin.mem_toFinset.mpr hyF
    have hmle : mF y hyF ≤ N :=
      Finset.le_sup (f := fun z : {z // z ∈ Ffin} ↦ mF z.val (hFfin.mem_toFinset.mp z.property))
        (Finset.mem_attach Ffin ⟨y, hyFin⟩)
    have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((mF y hyF : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmle 1)
    apply hmF y hyF
    rw [Metric.mem_ball]
    rcases y with ⟨_ | a⟩
    · exact lt_of_lt_of_le (hbad_none S N) hdiv
    · by_cases haC : a ∈ Cω
      · have haS : a ∈ S := Finset.mem_biUnion.mpr ⟨⟨some a⟩, hyFin, by simp [haC]⟩
        exact lt_of_lt_of_le (hbad_some S N a haS) hdiv
      · have hga : g ⟨some a⟩ = g ⟨none⟩ := by
          by_contra hne; exact haC (hgsupp hne)
        have hf₀a : f₀ ⟨some a⟩ = f₀ ⟨none⟩ := by
          by_contra hne; exact haC (subset_iUnion_of_subset 0 Subset.rfl hne)
        rw [hga, hf₀a]
        exact lt_of_lt_of_le (hbad_none S N) hdiv
  exact hbadO S N (hWsub (a := ⟨g, hgsupp⟩) hgW)

/-- **TBE-OP-2722** is true: the one-point Lindelöfization of `ℕ → Bool` is Tychonoff, not locally
compact, and `ℝ`-harmonic (`compactOpen = tIsbell = tSplit`). -/
theorem proved : CpTheoryAndFunctionSpaces.TychonoffRHarmonicNotLocallyCompact := by
  refine ⟨LindelofSpace, inferInstance, inferInstance, not_locallyCompactSpace, ?_, ?_⟩
  · exact le_antisymm
      (compactOpen_le_tPointwise.trans (tPointwise_le_tSplit.trans tSplit_le_tIsbell))
      tIsbell_le_compactOpen
  · exact le_antisymm
      ((tIsbell_le_compactOpen.trans compactOpen_le_tPointwise).trans tPointwise_le_tSplit)
      tSplit_le_tIsbell

end TopologyByExample.OpenProblems.Solutions.TbeOp3505.OnePointLindelof

end
end _Consolidated_007

-- Source: CpDimensionQuotients/CoordinateImage.lean
section _Consolidated_008

/-!
# Quotients defined by real-valued coordinates

The evaluation map for a family of continuous real functions maps onto its coordinate
image. For compact domains it is a quotient map, and a countable coordinate family
yields a metrizable space.

This file was written by Codex (OpenAI's AI model) working under the direction of Evgenii Pavlov.
-/

@[expose] public section

open Set Function Topology TopologicalSpace TopologyByExample.OpenProblems

namespace TopologyByExample.OpenProblems.Solutions.CpDimensionQuotients

variable {X : Type} [TopologicalSpace X]

/-- Evaluate every coordinate function at a point of the base space. -/
def evalMap (A : Set (CpSpace X)) (x : X) : A → ℝ := fun f ↦ f.val.val x
/-- The image of the simultaneous coordinate evaluation, with the subspace topology. -/
abbrev Image (A : Set (CpSpace X)) := Set.range (evalMap A)
/-- The continuous surjection onto the coordinate image. -/
def project (A : Set (CpSpace X)) : C(X, Image A) :=
  ⟨fun x ↦ ⟨_, mem_range_self x⟩, (continuous_pi fun f : A ↦ f.val.prop).subtype_mk _⟩

/-- Every point of the coordinate image has a representative in the base space. -/
theorem onto_project (A : Set (CpSpace X)) : Surjective (project A) := by
  rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

/-- The coordinate image of a compact space is compact. -/
instance modelCompact [CompactSpace X] (A : Set (CpSpace X)) : CompactSpace (Image A) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_pi fun f : A ↦ f.val.prop))

/-- For a compact domain, projection onto a coordinate image is a quotient map. -/
theorem quotient_project [CompactSpace X] (A : Set (CpSpace X)) :
    IsQuotientMap (project A) := .of_surjective_continuous (onto_project A) (project A).continuous

/-- Each coordinate in the defining family factors through the coordinate image. -/
theorem coord_factors [CompactSpace X] (A : Set (CpSpace X)) {f : CpSpace X} (hf : f ∈ A) :
    f ∈ range (pull (project A)) := (mem_pull_iff _ (quotient_project A) _).mpr fun _ _ he ↦
  congrFun (congrArg Subtype.val he) ⟨f, hf⟩

/-- Countably many real coordinates define a metrizable image. -/
theorem modelMetric (A : Set (CpSpace X)) [Countable A] : MetrizableSpace (Image A) :=
  inferInstanceAs (MetrizableSpace (range (evalMap A)))

/-- Countably many real coordinates define a second-countable image. -/
theorem modelSecond (A : Set (CpSpace X)) [Countable A] : SecondCountableTopology (Image A) :=
  inferInstanceAs (SecondCountableTopology (range (evalMap A)))

end TopologyByExample.OpenProblems.Solutions.CpDimensionQuotients

end
end _Consolidated_008
