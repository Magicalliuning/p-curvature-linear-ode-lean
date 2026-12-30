/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The rank-one arithmetic input is adapted from Cameron-Lyons.
Original predicates from The Formal Conjectures Authors.
-/
import PCurvatureLinearODE.RankOne
import PCurvatureLinearODE.ChallengeAudit

/-! Four original D02 first-order statements, deleting only the
Grothendieck criterion argument. No import of the gln Main module. -/
namespace D02Audit.Unconditional
open scoped PowerSeries Polynomial
open _root_.PCurvatureLinearODE.Transfer

theorem linear_lam_litt_order_one_omega
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := rank_one_omega a f hODE ω hω

theorem linear_lam_litt_order_one_integrality
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := by
  obtain ⟨ω,hω⟩ := integrality_implies_omega_integrality f N hN
  exact rank_one_omega a f hODE ω hω

theorem linear_lam_litt_order_one_algebraic_ode_omega
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := rank_one_homogeneous_rhs hODE hlin ω hω

theorem linear_lam_litt_order_one_algebraic_ode_integrality
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := rank_one_localized hODE hlin N hN

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_omega
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_integrality
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_omega
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_integrality
