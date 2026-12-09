/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Monotone.Basic

/-!
# Alternating capture and reservation of finite sets

The arithmetic step in Pelayo-Gómez, *𝔡 = ω₁ implies 𝔞 = ω₁*, arXiv:2610.00639v1,
Lemmas 3.1–3.3. Given countably many pairs of families of finite sets, with each family
offering a nonempty set beyond every bound, choose one set from each family. Place them
in the order capture 0, reserve 0, capture 1, reserve 1, and so on. This makes each
reserved set disjoint from every capture, even when the families use different partitions.

This file was written by Codex (OpenAI, GPT-6) under the direction of Evgenii Pavlov.
-/

namespace TopologyByExample.OpenProblems.Solutions.Roitman

/-- Choose one nonempty finite block from each capture family, preserving a late disjoint
block for each reservation family. -/
public theorem splitBlocks (P : ℕ → ℕ → Finset ℕ)
    (hP : ∀ n b, ∃ j, (P n j).Nonempty ∧ ∀ k ∈ P n j, b ≤ k)
    (Q : ℕ → ℕ → Finset ℕ)
    (hQ : ∀ n b, ∃ j, (Q n j).Nonempty ∧ ∀ k ∈ Q n j, b ≤ k) :
    ∃ j : ℕ → ℕ, (∀ n, (P n (j n)).Nonempty ∧ ∀ k ∈ P n (j n), n ≤ k) ∧
      ∀ n, ∃ i, (Q n i).Nonempty ∧ (∀ k ∈ Q n i, n ≤ k) ∧
        ∀ m, Disjoint (P m (j m)) (Q n i) := by
  classical
  choose p hp hpLo using hP
  choose q hq hqLo using hQ
  let middle (n b : ℕ) := max b ((P n (p n b)).sup id) + 1
  let next (n b : ℕ) := max (middle n b) ((Q n (q n (middle n b))).sup id) + 1
  let start : ℕ → ℕ := fun n => Nat.rec 0 next n
  have hstep (n) : start (n+1) = next n (start n) := rfl
  have hbefore (n b) : b < middle n b := Nat.lt_succ_of_le (le_max_left ..)
  have hafter (n b) : middle n b < next n b := Nat.lt_succ_of_le (le_max_left ..)
  have hinc : StrictMono start := strictMono_nat_of_lt_succ fun n => by
    rw [hstep]
    exact (hbefore n _).trans (hafter n _)
  refine ⟨fun n => p n (start n), fun n => ⟨hp .., fun k hk =>
    (hinc.id_le n).trans (hpLo n _ k hk)⟩, fun n => ?_⟩
  let b := start n
  refine ⟨q n (middle n b), hq .., fun k hk =>
    (hinc.id_le n).trans ((hbefore n b).le.trans (hqLo n _ k hk)), fun m => ?_⟩
  rw [Finset.disjoint_left]
  intro k hkp hkq
  rcases le_or_gt m n with hmn | hnm
  · have hk : k < middle m (start m) := Nat.lt_succ_of_le <|
      (Finset.le_sup (f := id) hkp).trans (le_max_right ..)
    have hmid : middle m (start m) ≤ middle n b := by
      rcases hmn.eq_or_lt with rfl | hmn'
      · exact le_rfl
      · exact (hafter m (start m)).le.trans
          ((hinc.monotone (Nat.succ_le_of_lt hmn')).trans (hbefore n b).le)
    exact (hk.trans_le hmid).not_ge (hqLo n _ k hkq)
  · have hk : k < next n b := Nat.lt_succ_of_le <|
      (Finset.le_sup (f := id) hkq).trans (le_max_right ..)
    exact hk.not_ge ((hinc.monotone (Nat.succ_le_of_lt hnm)).trans (hpLo m _ k hkp))

end TopologyByExample.OpenProblems.Solutions.Roitman
