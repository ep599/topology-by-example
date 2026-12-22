/-
Copyright (c) 2026 Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov
-/
module

public import TopologyByExample.Theorems.EulerCorrection
public import TopologyByExample.Theorems.PrivateHomotopy
public import TopologyByExample.Theorems.ProjectionGroupSizes
import all TopologyByExample.Theorems.FiniteClopenTests
import TopologyByExample.Theorems.FiniteComponentRange
import all TopologyByExample.Theorems.FiniteSumMarker

/-!
# Prescribing Euler characteristic with finite corrections

Finite-dimensional zeroth homology gives finitely many clopen subsets.
Consequently the conjunction law for torsion of the homeomorphism group
applies throughout the construction. A point and the two-pole extension
of three discrete points have Euler characteristics one and minus one.
Varying their positive multiplicities preserves all the sum coordinates.

This file was written by OpenAI Codex (GPT-6) under the direction of Evgenii Pavlov.
-/

public section

open TopologicalSpace

namespace TopologyByExample.PrivateExtension

open IndependentProjection

/-- Projection preserves every rational Betti number, so the private extension
can replace a correction without changing its signed Euler characteristic. -/
theorem hasEuler {X : Type*} [TopologicalSpace X] {z : ℤ} (h : HasEuler X z) :
    HasEuler (PrivateExtension X) z := by
  let e (n) := homotopyEquivSingularHomologyEquiv ℚ (homotopyEquiv X) n
  obtain ⟨N, hv, hf, he⟩ := h
  refine ⟨N, fun n hn ↦ ?_, fun n ↦ ?_, ?_⟩
  · have := hv n hn
    exact (e n).injective.subsingleton
  · have := hf n
    exact Module.Finite.equiv (e n).symm
  · rw [← he]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [(e n).finrank_eq]

end TopologyByExample.PrivateExtension

namespace TopologyByExample.IndependentProjection

/-- The finite-clopen sum rules apply as soon as the rational Euler characteristic exists. -/
theorem FiniteRationalHomology.finiteClopens {X : Type*} [TopologicalSpace X]
    (h : FiniteRationalHomology X) : Finite (Clopens X) :=
  finiteClopens_of_finite_paths X (FiniteComponentRange.finite_of_finiteH0 ℚ (h.2 0))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Torsion of the homeomorphism group is conjunctive on spaces of finite
total rational homology, including disconnected spaces. -/
theorem torsion_sum_of_finiteRationalHomology (hx : FiniteRationalHomology X)
    (hy : FiniteRationalHomology Y) :
    TorsionHomeomorphismGroup (X ⊕ Y) ↔
      TorsionHomeomorphismGroup X ∧ TorsionHomeomorphismGroup Y := by
  have := hx.finiteClopens
  have := hy.finiteClopens
  exact torsionHomeomorphismGroup_sum_iff X Y

private theorem torsion_copies {a : ℤ} (h : HasEuler X a) (n : ℕ) :
    TorsionHomeomorphismGroup (positiveCopies X n) ↔ TorsionHomeomorphismGroup X := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (torsion_sum_of_finiteRationalHomology
      (exists_hasEuler_iff.mp ⟨_, h.copies n⟩) (exists_hasEuler_iff.mp ⟨_, h⟩)).trans
      (by rw [ih, and_self])

namespace SumCoordinates

variable {ι : Type*} (p : SumCoordinates ι)
  {P N : Type} [TopologicalSpace P] [TopologicalSpace N] [Nonempty P] [Nonempty N]

/-- Prescribe any integer by varying positive multiplicities of the two
corrections. Each sign is the same as for one copy of each summand. -/
theorem prescribe_signed [Nonempty X] (hx : p.admissible X) (rx : FiniteRationalHomology X)
    (ap : p.admissible P) (ep : HasEuler P 1) (an : p.admissible N) (en : HasEuler N (-1))
    (z : ℤ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty Y ∧ p.admissible Y ∧ HasEuler Y z ∧
      (TorsionHomeomorphismGroup Y ↔ TorsionHomeomorphismGroup X ∧
        TorsionHomeomorphismGroup P ∧ TorsionHomeomorphismGroup N) ∧
      ∀ i, p.changed Y i ↔ p.changed X i ∨ p.changed P i ∨ p.changed N i := by
  obtain ⟨a, ea⟩ := exists_hasEuler_iff.mpr rx
  let m := (z - a).toNat
  let n := (a - z).toNat
  obtain ⟨np, hp, cp⟩ := p.copies ap m
  obtain ⟨nn, hn, cn⟩ := p.copies an n
  have ac := p.closed _ _ hp hn
  have rp := exists_hasEuler_iff.mp ⟨_, ep.copies m⟩
  have rn := exists_hasEuler_iff.mp ⟨_, en.copies n⟩
  refine ⟨X ⊕ (positiveCopies P m ⊕ positiveCopies N n), inferInstance, inferInstance,
    p.closed _ _ hx ac, ?_, ?_, fun i ↦ ?_⟩
  · have e := ea.sum ((ep.copies m).sum (en.copies n))
    rw [mul_one, mul_neg_one] at e
    convert e using 1
    unfold m n
    omega
  · rw [torsion_sum_of_finiteRationalHomology rx (sum_finiteRationalHomology_iff.mpr ⟨rp, rn⟩),
      torsion_sum_of_finiteRationalHomology rp rn, torsion_copies ep, torsion_copies en]
  · rw [p.sum_iff _ _ hx ac, p.sum_iff _ _ hp hn, cp, cn]

/-- Any collection of admissible changes can be realised with either Euler sign
and with a fixed-point-free homeomorphism, provided both corrections fit. -/
theorem realise_unmarked_signed (t : Finset ι)
    (ap : p.admissible P) (ep : HasEuler P 1) (fp : p.Fits t P)
    (an : p.admissible N) (en : HasEuler N (-1)) (fn' : p.Fits t N)
    (supply : ∀ i ∈ t, ∃ (X : Type) (_ : TopologicalSpace X),
      Nonempty X ∧ p.admissible X ∧ FiniteRationalHomology X ∧ p.Fits t X ∧ p.changed X i)
    (E : Prop) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), p.admissible Y ∧
      ¬ HomeomorphismFixedPointProperty Y ∧ (EulerCharacteristicZeroSpace Y ↔ E) ∧
      ∀ i, p.changed Y i ↔ i ∈ t := by
  classical
  let C := fun (X : Type) [TopologicalSpace X] ↦ p.admissible X ∧ FiniteRationalHomology X
  have hp : C P := ⟨ap, exists_hasEuler_iff.mp ⟨_, ep⟩⟩
  obtain ⟨X, tx, nx, ⟨ax, rx⟩, fx, cx⟩ :=
    p.cover t C (fun _ _ h ↦ h.1) (fun X Y _ _ a b ↦
      ⟨p.closed X Y a.1 b.1, sum_finiteRationalHomology_iff.mpr ⟨a.2, b.2⟩⟩) hp fp t
      (fun i hi ↦ by
        obtain ⟨A, ta, na, aa, ra, fa, ca⟩ := supply i hi
        exact ⟨A, ta, na, ⟨aa, ra⟩, fa, ca⟩)
  obtain ⟨Y, ty, ny, ay, ey, _, cy⟩ :=
    p.prescribe_signed ax rx ap ep an en (if E then 0 else 1)
  refine ⟨Y ⊕ Y, inferInstance, p.closed _ _ ay ay, not_hfpp_double Y, ?_, fun i ↦ ?_⟩
  · rw [euler_double_iff, ← hasEuler_zero_iff]
    constructor
    · intro hz
      by_contra hn
      exact one_ne_zero ((ite_eq_right hn).symm.trans (ey.unique hz))
    · intro h
      rwa [ite_eq_left h] at ey
  · rw [p.sum_iff _ _ ay ay, or_self, cy]
    exact ⟨fun h ↦ h.elim (fx i) (Or.rec (fp i) (fn' i)), fun h ↦ Or.inl (cx i h)⟩

end SumCoordinates

end TopologyByExample.IndependentProjection
