/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the abelian integral theorem of constantterm/gln through Primitive,
and the first-order proof using arithmetic input from Cameron-Lyons.
-/
module

import compatibility.Primitive
import PCurvatureLinearODE.RankOne

namespace D02Primitive
open PowerSeries
open PCurvatureLinearODE.Transfer
open scoped Polynomial

def FiniteRing (f : ℚ⟦X⟧) : Prop :=
  ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k f ∈ T

lemma FiniteRing.deriv {f : ℚ⟦X⟧} (h : FiniteRing f) : FiniteRing (derivative f) := by
  obtain ⟨T,hT,hs⟩ := h
  refine ⟨T,hT,fun k => ?_⟩
  rw [coeff_derivative, ← Nat.cast_succ]
  exact T.mul_mem (hs _) (T.natCast_mem _)

theorem algebraic_of_iterate (n : ℕ) (f : ℚ⟦X⟧) (h : FiniteRing f)
    (ha : IsAlgebraic ℚ[X] (derivative^[n] f)) : IsAlgebraic ℚ[X] f := by
  induction n generalizing f with
  | zero => exact ha
  | succ n ih => exact primitive_algebraic f h (ih (derivative f) h.deriv ha)

/-- A single solution of arbitrary order, with just the two highest
derivatives in the equation. Neither the leading polynomial nor the
solution needs to be a unit at the expansion center. -/
theorem top_two_integral (m : ℕ) (f : ℚ⟦X⟧) (N : ℕ)
    (hN : IsCoeffIntegralAdjointInvNat f N)
    (P Q : ℚ[X]) (hQ : Q ≠ 0)
    (he : (Q : ℚ⟦X⟧) * derivative^[m+1] f = (P : ℚ⟦X⟧) * derivative^[m] f) :
    IsAlgebraic ℚ[X] f := by
  have h : FiniteRing f := ⟨ℤAdjoinInvNat N, Subalgebra.fg_def.mpr
    ⟨_,Set.finite_singleton _,rfl⟩,hN⟩
  refine algebraic_of_iterate m f h ?_
  obtain ⟨ω,hω,hf⟩ := integrality_implies_omega_integrality f N hN
  let a (n : ℕ) : ℚ[X] := if n = 0 then -P else Q
  refine rank_one_omega a _ ⟨by simpa [a] using hQ,?_⟩ _
    ⟨shift hω m,integral_jet hf (le_refl m)⟩
  rw [Function.iterate_succ_apply'] at he
  simp [a, Finset.sum_range_succ, he]

/-- Exact mathematical conclusion of the integration step of the
R2.H2.R1 reduction, with its extra two hypotheses retained. -/
theorem step_H2 :
    ∀ s : PowerSeries ℚ, constantCoeff s = 0 →
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T) →
      IsAlgebraic (Polynomial ℚ) (derivative s) →
      (¬ ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ derivative s * ↑Q = ↑P) →
      IsAlgebraic (Polynomial ℚ) s :=
  fun s _ h ha _ => primitive_algebraic s h ha

end D02Primitive

#print axioms D02Primitive.algebraic_of_iterate
#print axioms D02Primitive.top_two_integral
#print axioms D02Primitive.step_H2
