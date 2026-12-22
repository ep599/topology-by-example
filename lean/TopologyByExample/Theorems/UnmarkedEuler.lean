/-
Copyright (c) 2026 David R. MacIver, Evgenii Pavlov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evgenii Pavlov, David R. MacIver
-/
module

public import TopologyByExample.Theorems.EulerCorrection
public import TopologyByExample.Theorems.PrivateHomotopy
public import TopologyByExample.Theorems.ProjectionGroupSizes
import all TopologyByExample.Theorems.FiniteClopenTests
import TopologyByExample.Theorems.FiniteComponentRange
import all TopologyByExample.Theorems.FiniteSumMarker
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler corrections of opposite signs

For a fixed initial space, the attainable Euler characteristics form one
residue class modulo the gcd of the two corrections. A positive vector
in the kernel of the Euler map turns every Bézout solution into one with
strictly positive multiplicities. Finite rational homology gives the
finite clopen sets needed to track torsion at the same time.

This extends David R. MacIver's EulerCorrection and uses the doubling
argument from that file for the unit case. It also uses his sum criteria
for homeomorphism groups. The extension was written by OpenAI Codex
(GPT-6) under the direction of Evgenii Pavlov (@ep599).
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

/-- Translate a Bézout solution along the positive kernel vector `(-c,b)`.
The indices count copies after the first one. -/
theorem positive_solution {b c d : ℤ} (hb : 0 < b) (hc : c < 0) :
    (Int.gcd b c : ℤ) ∣ d ↔
      ∃ m n : ℕ, ((m : ℤ) + 1) * b + ((n : ℤ) + 1) * c = d := by
  constructor
  · rintro ⟨k, rfl⟩
    let u := Int.gcdA b c * k
    let v := Int.gcdB b c * k
    let t := 1 + |u| + |v|
    have ht : 0 ≤ t := by unfold t; positivity
    have hu : 1 ≤ u - t * c := by
      have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) ht
      linarith [neg_le_abs u, abs_nonneg v, show t = 1 + |u| + |v| from rfl]
    have hv : 1 ≤ v + t * b := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) ht
      linarith [neg_le_abs v, abs_nonneg u, show t = 1 + |u| + |v| from rfl]
    refine ⟨(u - t * c - 1).toNat, (v + t * b - 1).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.gcd_eq_gcd_ab]
    unfold u v
    ring
  · rintro ⟨m, n, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left b c) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right b c) _)

/-- Every integer in the admissible residue class can be realised, preserving
all disjunctions and the exact torsion criterion at the same time. -/
theorem prescribe_signed [Nonempty X] {a b c z : ℤ}
    (hx : p.admissible X) (ea : HasEuler X a)
    (ap : p.admissible P) (ep : HasEuler P b) (hb : 0 < b)
    (an : p.admissible N) (en : HasEuler N c) (hc : c < 0)
    (hz : (Int.gcd b c : ℤ) ∣ z - a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty Y ∧ p.admissible Y ∧ HasEuler Y z ∧
      (TorsionHomeomorphismGroup Y ↔ TorsionHomeomorphismGroup X ∧
        TorsionHomeomorphismGroup P ∧ TorsionHomeomorphismGroup N) ∧
      ∀ i, p.changed Y i ↔ p.changed X i ∨ p.changed P i ∨ p.changed N i := by
  obtain ⟨m, n, hmn⟩ := (positive_solution hb hc).mp hz
  have rx := exists_hasEuler_iff.mp ⟨_, ea⟩
  obtain ⟨np, hp, cp⟩ := p.copies ap m
  obtain ⟨nn, hn, cn⟩ := p.copies an n
  have ac := p.closed _ _ hp hn
  have rp := exists_hasEuler_iff.mp ⟨_, ep.copies m⟩
  have rn := exists_hasEuler_iff.mp ⟨_, en.copies n⟩
  refine ⟨X ⊕ (positiveCopies P m ⊕ positiveCopies N n), inferInstance, inferInstance,
    p.closed _ _ hx ac, ?_, ?_, fun i ↦ ?_⟩
  · have e := ea.sum ((ep.copies m).sum (en.copies n))
    rw [hmn, show a + (z - a) = z by omega] at e
    exact e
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
  obtain ⟨a, ea⟩ := exists_hasEuler_iff.mpr rx
  obtain ⟨Y, ty, ny, ay, ey, _, cy⟩ := p.prescribe_signed (z := if E then 0 else 1)
    ax ea ap ep (by decide) an en (by decide) (by simp)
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
