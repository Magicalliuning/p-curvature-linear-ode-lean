/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Higher
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases

/-! A counterexample to the implication from one integral solution to
flatness of the given system. This is not a counterexample to Lam–Litt. -/
namespace PCurvatureLinearODE.Transfer.Example
open Polynomial Matrix
open scoped PowerSeries

noncomputable def A : Matrix (Fin 2) (Fin 2) ℤ[X] := !![0,0;0,1]
noncomputable def Y : Fin 2 → ℚ⟦X⟧ := ![1,0]

theorem integral (i : Fin 2) (k p : ℕ) :
    Nat.Coprime (PowerSeries.coeff k (Y i)).den p := by
  fin_cases i <;> simp [Y, PowerSeries.coeff_one] <;> split <;> simp

theorem solves : Y 0 = 1 ∧
    ∀ i, PowerSeries.derivative (Y i) =
      ∑ j, ((A i j).map (Int.castRingHom ℚ) : ℚ⟦X⟧) * Y j := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two, A, Y]

theorem constant_higher (n : ℕ) : higher 1 A (n+1) = A := by
  induction n with
  | zero =>
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [Fund.higher_succ_apply, higher, A, Matrix.one_apply, Fin.sum_univ_two]
  | succ n ih =>
    ext i j : 2
    rw [Fund.higher_succ_apply, ih]
    fin_cases i <;> fin_cases j <;> simp [A, Fin.sum_univ_two]

theorem singular_not_zero (p : ℕ) (hp : p.Prime) :
    (higher 1 A p).det = 0 ∧ ¬ ZeroCurvature 1 A p := by
  have e : higher 1 A p = A := by
    simpa [Nat.sub_add_cancel hp.pos] using constant_higher (p-1)
  constructor
  · rw [e, Matrix.det_fin_two]; simp [A]
  · intro h
    have he := h 1 1 0
    rw [e] at he
    have hd : (p : ℤ) ∣ 1 := by simpa [A] using he
    exact hp.not_dvd_one (by exact_mod_cast hd)
end PCurvatureLinearODE.Transfer.Example

#print axioms PCurvatureLinearODE.Transfer.Example.integral
#print axioms PCurvatureLinearODE.Transfer.Example.solves
#print axioms PCurvatureLinearODE.Transfer.Example.singular_not_zero
