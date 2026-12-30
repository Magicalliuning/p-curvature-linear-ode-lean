/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.

Uses constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
especially PCurvatureTheory.eisenstein and AlmostIntegral.isAlgebraic.
The specialization to a finitely generated subalgebra is motivated by
the step LamLitt.lam_litt.variants.integrality_implies_algebraicity.R2.H2.R1.H2
of lefttosolve2/open-math-agents.
-/
module

import PCurvature.AbelianIntegrals.Main
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas

open PowerSeries PCurvatureTheory PCurvatureTheory.Den
open scoped Polynomial
namespace D02Primitive

/-- Only finitely many rational primes can obstruct membership in an
arbitrary valuation ring for a fixed finitely generated coefficient ring. -/
theorem coefficient_bound {T : Subalgebra ℤ ℚ} (hfg : T.FG) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℚ, (∀ n : ℕ, ¬ p ∣ n → ∀ x : ℚ, n * x ∈ V → x ∈ V) →
    ∀ x ∈ T, x ∈ V := by
  classical
  obtain ⟨s,rfl⟩ := hfg
  refine ⟨∏ x ∈ s, x.den, Finset.prod_pos (fun x _ => x.den_pos), ?_⟩
  intro p hp hN V hV x hx
  induction hx using Algebra.adjoin_induction with
  | mem q hq =>
    have hd : ¬ p ∣ q.den := fun h => hN (h.trans (Finset.dvd_prod_of_mem Rat.den hq))
    apply hV _ hd
    have he : (q.den : ℚ) * q = q.num := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
    rw [he]
    exact intCast_mem V _
  | algebraMap z => simpa using intCast_mem V z
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

/-- Dividing by the index n in formal integration costs at most N^n
at primes in the support of N, irrespective of the other factors of n. -/
theorem cancel_index {p N n M : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hn : 0 < n)
    (V : ValuationSubring ℚ)
    (hV : ∀ k : ℕ, ¬ p ∣ k → ∀ x : ℚ, k * x ∈ V → x ∈ V)
    (x : ℚ) (hx : IsIntegral ℤ (((M^n * n : ℕ) : ℚ) * x)) :
    (((M*N)^n : ℕ) : ℚ) * x ∈ V := by
  apply hV _ (Nat.not_dvd_ordCompl hp hn.ne')
  have hdiv : ordProj[p] n ∣ N^n :=
    (pow_dvd_pow_of_dvd hpN _).trans (pow_dvd_pow N (Nat.factorization_lt p hn.ne').le)
  have hmul : M^n * n ∣ (ordCompl[p] n) * (M*N)^n := by
    rw [mul_pow, mul_left_comm (ordCompl[p] n), mul_comm (ordCompl[p] n)]
    apply mul_dvd_mul_left
    calc
      n = (ordProj[p] n) * (ordCompl[p] n) := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ ∣ N^n * (ordCompl[p] n) := mul_dvd_mul_right hdiv _
  rw [← mul_assoc, ← Nat.cast_mul]
  exact int_iff.mp (int_dvd hx hmul) V

/-- Integration preserves algebraicity if the primitive has coefficients
in one finitely generated subalgebra of the rationals. The constant term
may be arbitrary and the derivative may be rational. -/
theorem primitive_algebraic (s : ℚ⟦X⟧)
    (hfg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hd : IsAlgebraic ℚ[X] (derivative s)) :
    IsAlgebraic ℚ[X] s := by
  obtain ⟨T,hT,hs⟩ := hfg
  obtain ⟨N,hN,hbound⟩ := coefficient_bound hT
  obtain ⟨M,hM,hder⟩ := PCurvatureTheory.eisenstein hd
  let c := coeff 0 s
  have hc : IsIntegral ℤ ((c.den : ℚ) * c) := by
    have e : (c.den : ℚ) * c = c.num := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr c.den_nz)).mp (Rat.num_div_den c).symm
    rw [e]
    exact intCast_mem (integralClosure ℤ ℚ) _
  refine PCurvatureTheory.AlmostIntegral.isAlgebraic ?_ hd
  refine ⟨M*N*c.den, Nat.mul_pos (Nat.mul_pos hM hN) c.den_pos, ?_⟩
  intro k
  cases k with
  | zero =>
    apply int_dvd hc
    rw [pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  | succ n =>
    have he : IsIntegral ℤ (((M^(n+1)*(n+1) : ℕ) : ℚ) * coeff (n+1) s) := by
      have h := hder n
      rw [coeff_derivative] at h
      push_cast
      rw [mul_assoc,mul_comm ((n : ℚ)+1)]
      exact h
    have ht : IsIntegral ℤ ((((M*N)^(n+1) : ℕ) : ℚ) * coeff (n+1) s) := by
      apply int_iff.mpr
      intro V
      obtain ⟨p,hp,hV⟩ := exists_prime V
      by_cases h : p ∣ N
      · exact cancel_index hp h (Nat.succ_pos n) V hV _ he
      · exact mul_mem (natCast_mem V _) (hbound p hp h V hV _ (hs _))
    exact int_dvd ht (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ (Nat.le_succ _)).trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)) _)

end D02Primitive
#print axioms PCurvatureTheory.AlmostIntegral.isAlgebraic
#print axioms D02Primitive.coefficient_bound
#print axioms D02Primitive.cancel_index
#print axioms D02Primitive.primitive_algebraic
