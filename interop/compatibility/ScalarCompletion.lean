/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The separable witness and algebraic subring are from constantterm/gln.
-/
module

import compatibility.CompleteSystem
import PCurvatureLinearODE.Clearing
import PCurvatureLinearODE.Rational

namespace D02Ordinary
open Polynomial PCurvatureTheory PCurvatureTheory.Reduce
open PCurvatureLinearODE.Transfer
open scoped PowerSeries

theorem derivative_alg {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    IsAlgebraic ℚ[X] (PowerSeries.derivative f) := by
  obtain ⟨P,h0,hne⟩ := PCurvatureTheory.exists_simple_root
    (R := ℚ[X]) (FaithfulSMul.algebraMap_injective _ _) hf
  have ev (p : ℚ[X][X]) : aeval f p ∈ alg ℚ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      exact (alg ℚ).mul_mem (isAlgebraic_algebraMap _) ((alg ℚ).pow_mem hf n)
  have residual (p : ℚ[X][X]) :
      PowerSeries.derivative (aeval f p) - aeval f p.derivative * PowerSeries.derivative f ∈ alg ℚ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
      exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,derivative_C_mul,derivative_X_pow]
      simp only [map_mul,map_pow,aeval_X,aeval_C,map_natCast,Reduce.algebraMap_eq]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,PowerSeries.derivative_pow,
        PowerSeries.derivative_coe]
      convert (alg ℚ).mul_mem ((alg ℚ).pow_mem hf n)
        (coe_mem_alg (derivative a)) using 1
      ring
  have hh := residual P
  rw [h0,map_zero,zero_sub] at hh
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) (ev _) (neg_mem_iff.mp hh)

theorem single_scalars {r : ℕ} (a : ℕ → ℚ[X]) (ha : (a r).coeff 0 ≠ 0)
    (f : Fin r → ℚ⟦X⟧) (j : Fin r)
    (he : ∀ k, ∑ i ∈ Finset.range (r+1), (a i : ℚ⟦X⟧) * PowerSeries.derivative^[i] (f k) = 0)
    (hw : (Matrix.of fun i k : Fin r => PowerSeries.derivative^[i.val] (f k)).det ≠ 0)
    (hknown : ∀ k, k ≠ j → IsAlgebraic ℚ[X] (f k))
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (PowerSeries.coeff · (f j))) : IsAlgebraic ℚ[X] (f j) := by
  obtain ⟨d,hd,b,hb⟩ := clear_operator r a
  have hq : (b r).coeff 0 ≠ 0 := by
    intro h
    have e := congrArg (fun p : ℚ[X] => p.coeff 0) (hb r le_rfl)
    rw [coeff_map,h,map_zero,coeff_C_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) ha e.symm
  let Y := Matrix.of fun i k : Fin r => PowerSeries.derivative^[i.val] (f k)
  have hk (k) (h : k ≠ j) (m : ℕ) : IsAlgebraic ℚ[X] (PowerSeries.derivative^[m] (f k)) := by
    induction m with
    | zero => exact hknown k h
    | succ m ih => rw [Function.iterate_succ_apply']; exact derivative_alg ih
  exact ordinary_complete (b r) (companion r b) hq Y hw
    (fun i k => companion_solves (a := b) PCurvatureLinearODE.Transfer.expand
      PowerSeries.derivative (clear_at_zero hb (f k) (he k)) i)
    j (fun i k h => hk k h i.val) _ (shift hω r) (fun i => integral_jet hint i.isLt.le)
    ⟨0,Nat.zero_lt_of_lt j.isLt⟩ j

end D02Ordinary
#print axioms D02Ordinary.derivative_alg
#print axioms D02Ordinary.single_scalars
