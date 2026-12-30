/-
Copyright 2026 Liuning Peng. Released under Apache 2.0, see LICENSE.
Uses the regularity predicate of The Formal Conjectures Authors.
-/
module

import PCurvatureLinearODE.RHS
import Mathlib.Algebra.MvPolynomial.PDeriv
/-!
A rational RHS may have different presentations witnessing regularity and
linearity.  Differentiate the identity between them in the dependent variables
and specialize at the initial jet.  This produces an ordinary linear operator,
even when the supplied linear presentation has a removable singularity.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries
variable {n : ℕ}

private lemma partial_time (i : Fin n) (q : ℚ[X]) :
    MvPolynomial.pderiv i.succ (polyToMv n q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    have h : polyToMv n X = MvPolynomial.X (0 : Fin (n+1)) := aeval_X _
    have hc : polyToMv n (C c) = MvPolynomial.C c := aeval_C _ _
    rw [h,hc,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero i)),mul_zero,mul_zero]

private lemma partial_linear (b : Fin n → ℚ[X]) (i : Fin n) :
    MvPolynomial.pderiv i.succ (∑ k, polyToMv n (b k) * MvPolynomial.X k.succ) =
      polyToMv n (b i) := by
  rw [map_sum,Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_mul,partial_time,MvPolynomial.pderiv_X_self,zero_mul,zero_add,mul_one]
  · intro k _ hk
    rw [MvPolynomial.pderiv_mul,partial_time,
      MvPolynomial.pderiv_X_of_ne (fun e => hk (Fin.succ_injective _ e)),zero_mul,mul_zero,add_zero]
  · simp

private lemma specialized (t : Fin (n+1) → ℚ[X]) (h : t 0 = X) (q : ℚ[X]) :
    MvPolynomial.aeval t (polyToMv n q) = q := by
  have e : (MvPolynomial.aeval t).comp (polyToMv n) = AlgHom.id ℚ ℚ[X] := by
    apply Polynomial.algHom_ext
    simp [polyToMv,h]
  exact AlgHom.congr_fun e q

private lemma evaluated_zero {ι : Type*} (t : ι → ℚ[X]) (q : MvPolynomial ι ℚ) :
    (MvPolynomial.aeval t q).eval 0 = q.eval (fun i => (t i).eval 0) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X]

private lemma cancel_presentations
    (p q : MvPolynomial (Fin (n+1)) ℚ) (b : Fin n → ℚ[X]) (Q : ℚ[X])
    (cross : p * polyToMv n Q = (∑ k, polyToMv n (b k) * MvPolynomial.X k.succ) * q)
    (t : Fin (n+1) → ℚ[X]) (ht : t 0 = X) :
    ∃ B : Fin n → ℚ[X], ∀ i, B i * Q = b i * MvPolynomial.aeval t q ^ 2 := by
  let L := ∑ k, polyToMv n (b k) * MvPolynomial.X k.succ
  let D (i : Fin n) := MvPolynomial.pderiv (R := ℚ) i.succ
  refine ⟨fun i => MvPolynomial.aeval t (D i p * q - p * D i q), fun i => ?_⟩
  have hd := congrArg (MvPolynomial.pderiv i.succ) cross
  rw [MvPolynomial.pderiv_mul,partial_time,mul_zero,add_zero,
      MvPolynomial.pderiv_mul,partial_linear] at hd
  have e : (D i p * q - p * D i q) * polyToMv n Q = polyToMv n (b i) * q^2 := by
    unfold D
    linear_combination q * hd - MvPolynomial.pderiv i.succ q * cross
  simpa only [map_mul,map_pow,specialized t ht] using congrArg (MvPolynomial.aeval t) e

/-- A regular homogeneous linear RHS has a presentation by polynomial
coefficients whose leading polynomial does not vanish at zero. -/
theorem ordinary_presentation {f : ℚ⟦X⟧} {g : MvRatFunc (Fin (n+1)) ℚ}
    (hODE : IsSolutionOfAlgebraicODE n f g)
    (hlin : IsLinearHomogeneousRHS n g) :
    ∃ (Q : ℚ[X]) (b : Fin n → ℚ[X]), Q.coeff 0 ≠ 0 ∧
      g = algebraMap _ (MvRatFunc (Fin (n+1)) ℚ)
        (∑ i, polyToMv n (b i) * MvPolynomial.X i.succ) /
        algebraMap _ (MvRatFunc (Fin (n+1)) ℚ) (polyToMv n Q) := by
  obtain ⟨p,q,hg,hq,_⟩ := hODE
  obtain ⟨Q,b,hQ,hb⟩ := hlin
  let pt : Fin (n+1) → ℚ⟦X⟧ := Fin.cases PowerSeries.X
    (fun i : Fin n => PowerSeries.derivative^[i.val] f)
  let t : Fin (n+1) → ℚ[X] := Fin.cases X
    (fun i : Fin n => C (PowerSeries.constantCoeff (PowerSeries.derivative^[i.val] f)))
  have ht : t 0 = X := rfl
  have hcv : (fun i => (t i).eval 0) = PowerSeries.constantCoeff ∘ pt := by
    funext i
    cases i using Fin.cases <;> simp [t,pt]
  let R := MvPolynomial (Fin (n+1)) ℚ
  let ρ := algebraMap R (MvRatFunc (Fin (n+1)) ℚ)
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have nq : ρ q ≠ 0 := by
    intro e
    have : q = 0 := inj (e.trans (map_zero ρ).symm)
    exact hq (by simp [this])
  have nz (u : ℚ[X]) (hu : u ≠ 0) : ρ (polyToMv n u) ≠ 0 := by
    intro e
    have : polyToMv n u = 0 := inj (e.trans (map_zero ρ).symm)
    exact hu ((specialized t ht u).symm.trans (by rw [this,map_zero]))
  have cross : p * polyToMv n Q = (∑ i, polyToMv n (b i) * MvPolynomial.X i.succ) * q := by
    apply inj
    rw [map_mul,map_mul]
    exact (div_eq_div_iff nq (nz Q hQ)).mp (hg.symm.trans hb)
  obtain ⟨B,hB⟩ := cancel_presentations p q b Q cross t ht
  let d := MvPolynomial.aeval t q ^ 2
  have hd : d.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold d
    rw [eval_pow,evaluated_zero,hcv]
    exact pow_ne_zero 2 hq
  have hd' : d ≠ 0 := fun e => hd (by rw [e,coeff_zero])
  refine ⟨d,B,hd,hb.trans ((div_eq_div_iff (nz Q hQ) (nz d hd')).mpr ?_)⟩
  rw [← map_mul, ← map_mul]
  apply congrArg ρ
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm,mul_right_comm (polyToMv n (B i)),← map_mul,← map_mul,hB]

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.ordinary_presentation
