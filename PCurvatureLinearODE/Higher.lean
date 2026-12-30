/-
Adapted from constantterm/gln, Apache-2.0 (see LICENSE).
Commit 9924a353b78b2920c20fdf585ae0e302d6206451
  PCurvature/Statement/Curvature.lean
  PCurvature/Basic/FundamentalMatrix.lean, selected lemmas
D02 modifications: minimal imports and local namespace to permit comparison
to the upstream definitions in the same Lean environment. No use of the
algebraicity theorem.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial Matrix
variable {R R' ι κ : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

noncomputable def higher (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 => q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n + higher q A n * A

def ZeroCurvature (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

namespace Fund
variable {α β γ : Type*}

theorem leibniz_pow (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a : R) (n : ℕ) : a * D (a ^ n) = n * a ^ n * D a := by
  induction n with
  | zero => simp [show D 1 = 0 by simpa using hD 1 1]
  | succ n ih => rw [pow_succ, hD]; push_cast; linear_combination a * ih

theorem leibniz_mul [Fintype β] (D : R →+ R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, hD, Finset.sum_add_distrib, add_comm, mul_comm]

theorem leibniz_smul (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (c : R) (M : Matrix α β R) :
    (c • M).map D = c • M.map D + D c • M := by
  ext i j
  simp [hD, mul_comm]

theorem higher_succ_apply (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) (i j : ι) : higher q A (n + 1) i j =
    q * derivative (higher q A n i j) - n * derivative q * higher q A n i j + ∑ k, higher q A n i k * A k j := rfl

end Fund
open Fund

theorem higher_map (f : R →+* R') (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higher (q.map f) (A.map (Polynomial.map f)) n = (higher q A n).map (Polynomial.map f) := by
  induction n with
  | zero => simp [higher]
  | succ n ih => exact Matrix.ext fun i j => by simp [higher_succ_apply, ih, Polynomial.map_sum]

theorem natDegree_higher_le {q : R[X]} {A : Matrix ι ι R[X]} {d : ℕ} (hq : q.natDegree ≤ d) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (n : ℕ) (i j : ι) : (higher q A n i j).natDegree ≤ n * d := by
  have h (p : R[X]) : (derivative p).natDegree ≤ p.natDegree := (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [higher, one_apply, h]
  | succ n ih =>
    rw [higher_succ_apply]
    refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    · exact (natDegree_mul_le_of_le hq ((h _).trans (ih j))).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast n).le ((h _).trans hq)) (ih j)).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (ih k) (hA k j)).trans_eq (by ring)

theorem higher_solves {B : Type*} [CommRing B] (f : R[X] →+* B) (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (hf : ∀ a, D (f a) = f (derivative a)) {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι κ B} (h : f q • Y.map D = A.map f * Y) (n : ℕ) :
    f q ^ n • Y.map D^[n] = (higher q A n).map f * Y := by
  induction n with
  | zero => simp [higher]
  | succ n ih =>
    have h1 := congrArg (·.map D) ih
    have h2 := congrArg ((higher q A n).map f * ·) h
    have h3 : (higher q A (n + 1)).map f = f q • ((higher q A n).map f).map D - (n * D (f q)) • (higher q A n).map f +
        (higher q A n).map f * A.map f := by ext; simp [higher_succ_apply, hf, mul_apply]
    simp only [leibniz_smul _ hD, leibniz_mul _ hD, Matrix.mul_smul] at h1 h2
    rw [Function.iterate_succ', ← Matrix.map_map, h3]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    linear_combination (norm := module) f q • h1 + h2 - (n * D (f q)) • ih - leibniz_pow _ hD (f q) n • Y.map D^[n]

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.higher_solves
#print axioms PCurvatureLinearODE.Transfer.natDegree_higher_le
#print axioms PCurvatureLinearODE.Transfer.higher_map
