/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.QuadraticPair

/-!
Descent from the first component of a positive power. Its polynomial
in the original component has degree exactly the exponent, even when
the norm vanishes.
-/
noncomputable section
namespace D02Quadratic
open Polynomial
open scoped PowerSeries
variable {K : Type} [Field K] [CharZero K]
variable {t r u v : K⟦X⟧}

def dicksonHalf (c : K) : ℕ → K[X][X]
  | 0 => 1
  | 1 => X
  | k+2 => C 2 * X * dicksonHalf c (k+1) - C (C c) * dicksonHalf c k

theorem dickson_degree (c : K) (k : ℕ) : (dicksonHalf c k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [dicksonHalf]
  | one => simp [dicksonHalf]
  | more k ih ih' =>
    have hp : dicksonHalf c (k+1) ≠ 0 := fun e => by simp [e] at ih'
    have htop : (C 2 * X * dicksonHalf c (k+1)).natDegree = k+2 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr two_ne_zero) X_ne_zero) hp,
        natDegree_C_mul_X _ two_ne_zero,ih']
      omega
    rw [dicksonHalf,natDegree_sub_eq_left_of_natDegree_lt,htop]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [htop,ih];omega)

theorem dickson_eval (c : K) (hn : norm t u v = PowerSeries.C c) (k : ℕ) :
    aeval u (dicksonHalf c k) = (powers t u v k).1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [dicksonHalf,powers]
  | one => simp [dicksonHalf,powers]
  | more k ih ih' =>
    rw [dicksonHalf,map_sub,map_mul,map_mul,map_mul,aeval_C,aeval_C,aeval_X,
      ih,ih',trace_recurrence,hn]
    rw [map_ofNat]
    simp [PowerSeries.algebraMap_apply']

theorem Pair.descend (ht : PowerSeries.derivative t = 2) (h : Pair t r u v)
    {k : ℕ} (hk : 0 < k) (ha : IsAlgebraic K[X] (powers t u v k).1) :
    IsAlgebraic K[X] u := by
  obtain ⟨c,hc⟩ := h.conserved ht
  have hd : (dicksonHalf c k).natDegree ≠ 0 := by rw [dickson_degree];exact hk.ne'
  have hp : dicksonHalf c k ≠ 0 := fun e => hd (by rw [e,natDegree_zero])
  rw [← dickson_eval c hc] at ha
  exact IsAlgebraic.of_aeval _ hd (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hp)) ha

end D02Quadratic
#print axioms D02Quadratic.dickson_degree
#print axioms D02Quadratic.dickson_eval
#print axioms D02Quadratic.Pair.descend
