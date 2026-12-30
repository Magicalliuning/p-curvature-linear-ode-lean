/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.HalfPair
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Descent for powers with algebraic, possibly nonconstant norm. -/
noncomputable section
namespace D02Half
open Polynomial
open scoped PowerSeries
variable {K : Type} [Field K] [CharZero K]
variable {x u v : K⟦X⟧}

local instance : FaithfulSMul K[X] K⟦X⟧ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y h => by
    simpa [PowerSeries.algebraMap_apply'] using h

section
variable {R : Type} [CommRing R] [IsDomain R]

def tracePoly (c : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n+2 => C 2 * X * tracePoly c (n+1) - C c * tracePoly c n

theorem trace_degree (c : R) (h2 : (2 : R) ≠ 0) (k : ℕ) :
    (tracePoly c k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tracePoly]
  | one => simp [tracePoly]
  | more k ih ih' =>
    have hp : tracePoly c (k+1) ≠ 0 := fun e => by simp [e] at ih'
    have htop : (C 2 * X * tracePoly c (k+1)).natDegree = k+2 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr h2) X_ne_zero) hp,
        natDegree_C_mul_X _ h2,ih']
      omega
    rw [tracePoly,natDegree_sub_eq_left_of_natDegree_lt,htop]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [htop,ih];omega)

theorem trace_eval [Algebra R K⟦X⟧] (c : R) (hn : N x u v = algebraMap R K⟦X⟧ c)
    (k : ℕ) : aeval u (tracePoly c k) = (pw x u v k).1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tracePoly,pw]
  | one => simp [tracePoly,pw]
  | more k ih ih' =>
    rw [tracePoly,map_sub,map_mul,map_mul,map_mul,aeval_C,aeval_C,aeval_X,
      ih,ih',trace_recurrence,hn,map_ofNat]

end

theorem descend (hn : IsAlgebraic K[X] (N x u v)) {k : ℕ} (hk : 0 < k)
    (ha : IsAlgebraic K[X] (pw x u v k).1) : IsAlgebraic K[X] u := by
  let R := Subalgebra.algebraicClosure K[X] K⟦X⟧
  let c : R := ⟨_,hn⟩
  have h2 : (2 : R) ≠ 0 := by
    intro he
    have h := congrArg (PowerSeries.constantCoeff.comp (algebraMap R K⟦X⟧)) he
    rw [map_ofNat,map_zero] at h
    exact two_ne_zero h
  have hd : (tracePoly c k).natDegree ≠ 0 := by rw [trace_degree c h2];exact hk.ne'
  have hp : tracePoly c k ≠ 0 := fun e => hd (by rw [e,natDegree_zero])
  have hu : IsAlgebraic R u := by
    refine IsAlgebraic.of_aeval _ hd (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hp)) ?_
    rw [trace_eval (x := x) (v := v) c rfl]
    exact isAlgebraic_algebraMap (⟨_,ha⟩ : R)
  exact hu.restrictScalars K[X]

end D02Half
#print axioms D02Half.trace_degree
#print axioms D02Half.trace_eval
#print axioms D02Half.descend
