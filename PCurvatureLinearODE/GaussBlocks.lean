/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Blocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The ordinary Gauss differential operator in characteristic p. -/
noncomputable section
open Polynomial
namespace PCurvatureLinearODE

lemma coeff_hypergeomOp {K : Type*} [Field K] (a b c : K) (y : K[X]) (n : ℕ) :
    (X * (1 - X) * derivative^[2] y +
      (C c - C (a + b + 1) * X) * derivative y + C (-a * b) * y).coeff n =
    ((n : K) + 1) * ((n : K) + c) * y.coeff (n + 1) -
      ((n : K) + a) * ((n : K) + b) * y.coeff n := by
  have e : X * (1 - X) * derivative^[2] y =
      X * derivative (derivative y) - X * (X * derivative (derivative y)) := by
    change X * (1 - X) * derivative (derivative y) = _
    ring
  rw [e, sub_mul, mul_assoc (C (a+b+1))]
  rcases n with _ | (_ | n) <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative, Nat.cast_zero, Nat.cast_succ] <;> ring

/-- A local certificate allowing termination at u and v, with a new start at w+1.
The case v = w+1 is a one-term second block. -/
theorem exists_two_hypergeom_sols_mod_p {p : ℕ} [Fact p.Prime]
    {u w v : ℕ} (huw : u < w) (hwv : w < v) (hvp : v < p) :
    let a : ZMod p := -(u : ZMod p)
    let b : ZMod p := -(v : ZMod p)
    let c : ZMod p := -(w : ZMod p)
    ∃ y : Fin 2 → (ZMod p)[X],
      (Matrix.of fun i j : Fin 2 => derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin 2,
        X * (1 - X) * derivative^[2] (y j) +
        (C c - C (a + b + 1) * X) * derivative (y j) +
        C (-a * b) * (y j) = 0 := by
  intro a b c
  let P (n : ℕ) := ((n : ZMod p) + 1) * ((n : ZMod p) + c)
  let Q (n : ℕ) := ((n : ZMod p) + a) * ((n : ZMod p) + b)
  have nonzero (n : ℕ) (hn : n < v) : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have inside (n : ℕ) (hn : n < v) (hne : n ≠ w) : P n ≠ 0 := by
    refine mul_ne_zero (by simpa using nonzero n hn) ?_
    rw [show c = -(w : ZMod p) from rfl, ← sub_eq_add_neg]
    intro he
    have hv := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hne hv
  obtain ⟨f, g, hW, hf, hg⟩ := two_blocks P Q u w v huw hwv (nonzero w hwv)
    (by simp [P, c]) (by simp [Q, a]) (by simp [Q, b]) inside
  let y : Fin 2 → (ZMod p)[X] := ![f, g]
  refine ⟨y, ?_, fun j => ?_⟩
  · rw [Matrix.det_fin_two]
    simpa [y, mul_comm] using hW
  · ext n
    rw [coeff_hypergeomOp, coeff_zero, sub_eq_zero]
    fin_cases j
    · exact hf n
    · exact hg n

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.coeff_hypergeomOp
#print axioms PCurvatureLinearODE.exists_two_hypergeom_sols_mod_p
