/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Predicates adapted from The Formal Conjectures Authors.
-/
module

import compatibility.Independent
import PCurvatureLinearODE.RegularOperator

namespace D02Ordinary
open PCurvatureLinearODE.Transfer PowerSeries
open scoped Polynomial

variable {n : ℕ} {g : MvRatFunc (Fin (n+1)) ℚ}

def Complement (n : ℕ) (g : MvRatFunc (Fin (n+1)) ℚ) (f : ℚ⟦X⟧) : Prop :=
  ∃ (F : Fin n → ℚ⟦X⟧) (j : Fin n), F j = f ∧
    (∀ k, k ≠ j → IsSolutionOfAlgebraicODE n (F k) g ∧ IsAlgebraic ℚ[X] (F k)) ∧
    IndependentExcept (Matrix.of fun i k : Fin n => derivative^[i.val] (F k)) j

theorem litt_omega_of_complement {f : ℚ⟦X⟧}
    (he : IsSolutionOfAlgebraicODE n f g) (hl : IsLinearHomogeneousRHS n g)
    (hc : Complement n g f) (ω : Nat.Primes → ℤ)
    (hw : omegaSuperlinear ω ∧ omegaIntegral ω (coeff · f)) : IsAlgebraic ℚ[X] f := by
  obtain ⟨F,j,rfl,ha,hi⟩ := hc
  obtain ⟨a,hq,h⟩ := common_ordinary_operator he hl
  refine scalar_independent a hq F j (fun k => h _ ?_) hi (fun k hk => (ha k hk).2) ω hw.1 hw.2
  by_cases hk : k = j
  · rwa [hk]
  · exact (ha k hk).1

theorem litt_integral_of_complement {f : ℚ⟦X⟧}
    (he : IsSolutionOfAlgebraicODE n f g) (hl : IsLinearHomogeneousRHS n g)
    (hc : Complement n g f) (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic ℚ[X] f := by
  obtain ⟨ω,hω⟩ := integrality_implies_omega_integrality f N hN
  exact litt_omega_of_complement he hl hc ω hω

end D02Ordinary
#print axioms D02Ordinary.litt_omega_of_complement
#print axioms D02Ordinary.litt_integral_of_complement
