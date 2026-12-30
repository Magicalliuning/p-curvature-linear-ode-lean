/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PCurvatureLinearODE.ConstantCoefficients

/-!
The affine constant-coefficient case of the two reverse implications in
FormalConjectures/LittProblems/1.lean. For this class the stronger conclusion
is polynomiality, using only a finite window at arbitrarily large primes.
The solution is a single rational formal power series.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open PowerSeries
open scoped Polynomial

def IsAffineConstantRHS (n : ℕ) (g : MvRatFunc (Fin (n+1)) ℚ) : Prop :=
  ∃ (c : ℚ) (b : Fin n → ℚ),
    g = algebraMap (MvPolynomial (Fin (n+1)) ℚ) (MvRatFunc (Fin (n+1)) ℚ)
      (MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i.succ)

variable {n : ℕ} {f : ℚ⟦X⟧} {g : MvRatFunc (Fin (n+1)) ℚ}

private lemma eval_const {ι : Type*} (pt : ι → ℚ⟦X⟧) (q : MvPolynomial ι ℚ) :
    constantCoeff (MvPolynomial.aeval pt q) = q.eval (constantCoeff ∘ pt) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Function.comp_apply]

lemma affine_evaluation (hODE : IsSolutionOfAlgebraicODE n f g) (ha : IsAffineConstantRHS n g) :
    ∃ (c : ℚ) (b : Fin n → ℚ),
      derivative^[n] f = C c + ∑ i : Fin n, C (b i) * derivative^[i.val] f := by
  obtain ⟨c,b,hb⟩ := ha
  refine ⟨c,b,?_⟩
  obtain ⟨p,q,hg,hq,he⟩ := hODE
  let pt : Fin (n+1) → ℚ⟦X⟧ := Fin.cases X (fun i : Fin n => derivative^[i.val] f)
  let P : MvPolynomial (Fin (n+1)) ℚ :=
    MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i.succ
  let ρ := algebraMap (MvPolynomial (Fin (n+1)) ℚ) (MvRatFunc (Fin (n+1)) ℚ)
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have hne : ρ q ≠ 0 := by
    intro e
    have h : q = 0 := inj (e.trans (map_zero ρ).symm)
    exact hq (by simp [h])
  have hPQ : p = P * q := inj (by
    rw [map_mul]
    exact (div_eq_iff hne).mp (hg.symm.trans hb))
  have hqr : MvPolynomial.aeval pt q ≠ 0 := by
    intro h
    apply hq
    rw [← eval_const pt q, h, map_zero]
  have sol : derivative^[n] f * MvPolynomial.aeval pt q = MvPolynomial.aeval pt p := he
  rw [hPQ,map_mul] at sol
  have h : derivative^[n] f = MvPolynomial.aeval pt P := mul_right_cancel₀ hqr sol
  simpa [P,pt,PowerSeries.algebraMap_apply] using h

lemma homogeneous_vanish (b : Fin n → ℚ)
    (he : derivative^[n] f = ∑ i : Fin n, C (b i) * derivative^[i.val] f)
    (hf : PrimeWindows n f) : derivative^[n] f = 0 := by
  let a (j : ℕ) := if h : j < n then -b ⟨j,h⟩ else 1
  refine constant_coeff_vanish n a f (by simp [a]) ?_ hf
  rw [Finset.sum_range_succ, Finset.sum_range]
  have h (i : Fin n) : C (a i.val) * derivative^[i.val] f =
      -(C (b i) * derivative^[i.val] f) := by simp [a,i.isLt]
  simp only [h,Finset.sum_neg_distrib]
  rw [show a n = 1 by simp [a],map_one,one_mul,← he,neg_add_cancel]

theorem affine_polynomial (hODE : IsSolutionOfAlgebraicODE n f g)
    (ha : IsAffineConstantRHS n g) (hw : PrimeWindows (n+1) f) :
    f = (trunc (n+1) f : ℚ[X]) := by
  obtain ⟨c,b,he⟩ := affine_evaluation hODE ha
  have hd := congrArg (derivative (R := ℚ)) he
  have comm (k : ℕ) : derivative (derivative^[k] f) = derivative^[k] (derivative f) := by
    rw [← Function.iterate_succ_apply' (derivative (R := ℚ)) k f, Function.iterate_succ_apply]
  have each (i : Fin n) : derivative (C (b i) * derivative^[i.val] f) =
      C (b i) * derivative^[i.val] (derivative f) := by simp [comm]
  have hg : derivative^[n] (derivative f) =
      ∑ i : Fin n, C (b i) * derivative^[i.val] (derivative f) := by
    simpa only [map_add, map_sum, derivative_C, zero_add, comm, each] using hd
  exact trunc_of_derivative_zero (r := n+1) (homogeneous_vanish (n := n) (f := derivative f) b hg hw.deriv)

theorem affine_omega (hODE : IsSolutionOfAlgebraicODE n f g)
    (ha : IsAffineConstantRHS n g) (ω : Nat.Primes → ℤ)
    (hω : omegaSuperlinear ω ∧ omegaIntegral ω (coeff · f)) :
    IsAlgebraic ℚ[X] f ∧ ∃ N : ℕ, N ≠ 0 ∧ IsCoeffIntegralAdjointInvNat f N :=
  trunc_conclusions (affine_polynomial hODE ha (windows_of_omega hω.1 hω.2 _))

theorem affine_integral (hODE : IsSolutionOfAlgebraicODE n f g)
    (ha : IsAffineConstantRHS n g) (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic ℚ[X] f := by
  obtain ⟨ω,hω⟩ := integrality_implies_omega_integrality f N hN
  exact (affine_omega hODE ha ω hω).1

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.affine_evaluation
#print axioms PCurvatureLinearODE.Transfer.affine_polynomial
#print axioms PCurvatureLinearODE.Transfer.affine_omega
#print axioms PCurvatureLinearODE.Transfer.affine_integral
