/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PCurvature.Statement
import PCurvatureLinearODE.ScalarTransfer
import PCurvatureLinearODE.RHS
import PCurvatureLinearODE.RationalSystem

/-! This optional file imports the actual statement module from
constantterm/gln 9924a353b78b. The algebraicity theorem is a parameter. -/
namespace PCurvatureLinearODE.Transfer
open Polynomial

theorem higher_eq_upstream {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    PCurvatureTheory.higher q A n = higher q A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PCurvatureTheory.higher, higher, ih]

theorem system_iff_upstream : SystemCriterion ↔ PCurvatureTheory.Grothendieck := by
  unfold PCurvatureTheory.Grothendieck PCurvatureTheory.ZeroCurvature
  simp only [higher_eq_upstream]
  exact Iff.rfl

theorem scalar_of_upstream (h : PCurvatureTheory.Grothendieck) : ScalarCriterion :=
  scalar_of_system (system_iff_upstream.mpr h)

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.system_iff_upstream
#print axioms PCurvatureLinearODE.Transfer.scalar_of_upstream
