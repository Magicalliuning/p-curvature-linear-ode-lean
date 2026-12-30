/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the solution predicate of The Formal Conjectures Authors.
-/
module

import PCurvatureLinearODE.RegularOperator

/-!
For every order and fixed power series the two existence questions
are equivalent. In the scalar formulation the leading coefficient
must be nonzero at the center. No rank or integrality hypothesis enters.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries

variable {n : ℕ} {f : ℚ⟦X⟧}

def OrdinarySolution (n : ℕ) (a : ℕ → ℚ[X]) (f : ℚ⟦X⟧) : Prop :=
  (a n).coeff 0 ≠ 0 ∧
  ∑ i ∈ Finset.range (n+1), (a i : ℚ⟦X⟧) * PowerSeries.derivative^[i] f = 0

def ordinaryRHS (n : ℕ) (a : ℕ → ℚ[X]) : MvRatFunc (Fin (n+1)) ℚ :=
  algebraMap _ (MvRatFunc (Fin (n+1)) ℚ)
    (∑ i : Fin n, polyToMv n (-a i.val) * MvPolynomial.X i.succ) /
  algebraMap _ (MvRatFunc (Fin (n+1)) ℚ) (polyToMv n (a n))

theorem OrdinarySolution.linear {a : ℕ → ℚ[X]} (h : OrdinarySolution n a f) :
    IsLinearHomogeneousRHS n (ordinaryRHS n a) :=
  ⟨a n, fun i => -a i.val, fun e => h.1 (by rw [e,coeff_zero]),rfl⟩

theorem OrdinarySolution.rhs {a : ℕ → ℚ[X]} (h : OrdinarySolution n a f) :
    IsSolutionOfAlgebraicODE n f (ordinaryRHS n a) := by
  let pt : Fin (n+1) → ℚ⟦X⟧ := Fin.cases PowerSeries.X
    (fun i : Fin n => PowerSeries.derivative^[i.val] f)
  have ev (q : ℚ[X]) : MvPolynomial.aeval pt (polyToMv n q) = (q : ℚ⟦X⟧) := by
    have e : (MvPolynomial.aeval pt).comp (polyToMv n) =
        (coeToPowerSeries.algHom ℚ : ℚ[X] →ₐ[ℚ] ℚ⟦X⟧) := by
      apply Polynomial.algHom_ext
      simp [polyToMv,pt]
    simpa using AlgHom.congr_fun e q
  have hc (q : MvPolynomial (Fin (n+1)) ℚ) :
      PowerSeries.constantCoeff (MvPolynomial.aeval pt q) =
        q.eval (PowerSeries.constantCoeff ∘ pt) := by
    induction q using MvPolynomial.induction_on with
    | C x => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      simp only [map_mul,hp,MvPolynomial.aeval_X,MvPolynomial.eval_X,Function.comp_apply]
  refine ⟨∑ i : Fin n, polyToMv n (-a i.val) * MvPolynomial.X i.succ,
    polyToMv n (a n),rfl,?_,?_⟩
  · change (polyToMv n (a n)).eval (PowerSeries.constantCoeff ∘ pt) ≠ 0
    rw [← hc,ev,← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_coe]
    exact h.1
  · have e := h.2
    rw [Finset.sum_range_succ,Finset.sum_range] at e
    change PowerSeries.derivative^[n] f * MvPolynomial.aeval pt (polyToMv n (a n)) =
      MvPolynomial.aeval pt (∑ i : Fin n, polyToMv n (-a i.val) * MvPolynomial.X i.succ)
    rw [ev,mul_comm,eq_neg_of_add_eq_zero_right e,← Finset.sum_neg_distrib,map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [ev,pt]

theorem linear_rhs_iff_ordinary :
    (∃ g, IsSolutionOfAlgebraicODE n f g ∧ IsLinearHomogeneousRHS n g) ↔
    ∃ a, OrdinarySolution n a f := by
  constructor
  · rintro ⟨g,h,hl⟩
    obtain ⟨a,ha,hs⟩ := common_ordinary_operator h hl
    exact ⟨a,ha,hs f h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,h.rhs,h.linear⟩

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.linear_rhs_iff_ordinary
