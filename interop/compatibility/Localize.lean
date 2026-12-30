/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Applies the Eisenstein theorem of constantterm/gln to the localization
predicate of The Formal Conjectures Authors.
-/
module

import PCurvature.EquivalentForms.Eisenstein
import PCurvatureLinearODE.Linear

open PowerSeries PCurvatureLinearODE.Transfer
open scoped Polynomial
namespace D02Ordinary

theorem localized_of_algebraic {f : ℚ⟦X⟧} (h : IsAlgebraic ℚ[X] f) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  obtain ⟨M,hM,he⟩ := PCurvatureTheory.eisenstein h
  have hx : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hm : 1 / (M : ℚ) ∈ ℤAdjoinInvNat M :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  refine ⟨M,fun n => ?_⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (he n)
  have ha' : (a : ℚ) = (M : ℚ)^(n+1) * coeff n f := ha
  have hall := (ℤAdjoinInvNat M).mul_mem ((ℤAdjoinInvNat M).pow_mem hm (n+1))
    ((ℤAdjoinInvNat M).intCast_mem a)
  rw [ha', ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hx, one_pow, one_mul] at hall
  exact hall

theorem localized_derivative {f : ℚ⟦X⟧} {N : ℕ} (h : IsCoeffIntegralAdjointInvNat f N) :
    IsCoeffIntegralAdjointInvNat (derivative f) N := by
  intro k
  rw [coeff_derivative, ← Nat.cast_succ]
  exact (ℤAdjoinInvNat N).mul_mem (h _) ((ℤAdjoinInvNat N).natCast_mem _)

end D02Ordinary
#print axioms D02Ordinary.localized_of_algebraic
#print axioms D02Ordinary.localized_derivative
