/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The abelian integral input is from constantterm/gln. The rank-one
arithmetic input is adapted from Cameron-Lyons as documented in NOTICE.
-/
module

import compatibility.Almost
import PCurvature.AbelianIntegrals.Main
import PCurvatureLinearODE.RankOne
import Mathlib.LinearAlgebra.Matrix.Block

/-!
An arbitrary-order single-solution result at an ordinary point.
To complement the given column we use only the lower monomials.
The resulting flatness is used for denominator bounds, so this proof
needs neither the general Grothendieck criterion nor an algebraicity
assumption on the primitive.
-/
namespace D02Ordinary
open PCurvatureLinearODE.Transfer PowerSeries
open scoped Polynomial

private theorem deriv_monomial_zero {i j : ℕ} (h : j < i) :
    derivative^[i] ((X : ℚ⟦X⟧)^j) = 0 := by
  ext k
  rw [coeff_iterate_derivative,coeff_X_pow, map_zero]
  split
  · omega
  · simp

private theorem deriv_diag (i : ℕ) : derivative^[i] ((X : ℚ⟦X⟧)^i) ≠ 0 := by
  intro e
  have h := congrArg (coeff 0) e
  rw [coeff_iterate_derivative,coeff_X_pow,map_zero,zero_add] at h
  exact (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos 0 i).ne' :
    (((0:ℕ)+1).ascFactorial i : ℚ) ≠ 0) (by simpa using h)

private theorem deriv_integral (j : ℕ) (ω : Nat.Primes → ℤ) :
    omegaIntegral ω (coeff · ((X : ℚ⟦X⟧)^j)) := by
  intro p k _
  dsimp only
  rw [coeff_X_pow]
  split <;> simp

private theorem descend {f : ℚ⟦X⟧} {m : ℕ} (h : IsAlgebraic ℚ[X] (derivative^[m] f))
    (hb : ∀ i ≤ m, PCurvatureTheory.AlmostIntegral (derivative^[i] f)) :
    IsAlgebraic ℚ[X] f := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih ((hb m (by omega)).isAlgebraic h) (fun i hi => hb i (by omega))

private noncomputable def twoCoeff (m : ℕ) (P Q : ℤ[X]) (i : ℕ) :=
  if i = m then -P else if i = m+1 then Q else 0

private theorem two_eq {m : ℕ} {P Q : ℤ[X]} {f : ℚ⟦X⟧}
    (he : PCurvatureLinearODE.Transfer.expand Q * derivative^[m+1] f =
      PCurvatureLinearODE.Transfer.expand P * derivative^[m] f) :
    ∑ i ∈ Finset.range (m+1+1), PCurvatureLinearODE.Transfer.expand (twoCoeff m P Q i) *
        derivative^[i] f = 0 := by
  have hz : ∑ i ∈ Finset.range m, PCurvatureLinearODE.Transfer.expand (twoCoeff m P Q i) *
        derivative^[i] f = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [twoCoeff, show i ≠ m by omega, show i ≠ m+1 by omega]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hz]
  rw [Function.iterate_succ_apply] at he
  simp [twoCoeff,he]

theorem top_two_omega (m : ℕ) (P Q : ℤ[X]) (hQ : Q.coeff 0 ≠ 0) (f : ℚ⟦X⟧)
    (he : PCurvatureLinearODE.Transfer.expand Q * derivative^[m+1] f =
      PCurvatureLinearODE.Transfer.expand P * derivative^[m] f)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω) (hint : omegaIntegral ω (coeff · f)) :
    IsAlgebraic ℚ[X] f := by
  by_cases hz : derivative^[m] f = 0
  · exact (trunc_conclusions (trunc_of_derivative_zero hz)).1
  let a := twoCoeff m P Q
  have ht : a (m+1) = Q := by simp [a,twoCoeff]
  let y (j : Fin (m+1)) := if j.val = m then f else X ^ j.val
  have hs (j : Fin (m+1)) : ∑ i ∈ Finset.range (m+1+1),
      PCurvatureLinearODE.Transfer.expand (a i) * derivative^[i] (y j) = 0 := by
    apply two_eq
    unfold y
    split
    · exact he
    · rw [deriv_monomial_zero (by omega : j.val < m+1),
        deriv_monomial_zero (by omega : j.val < m), mul_zero, mul_zero]
  have hi (j : Fin (m+1)) : omegaIntegral ω (coeff · (y j)) := by
    unfold y
    split
    · exact hint
    · exact deriv_integral _ _
  let W := Matrix.of fun i j : Fin (m+1) => derivative^[i.val] (y j)
  have hw : W.det ≠ 0 := by
    have htri : W.IsUpperTriangular := by
      intro i j h
      change j < i at h
      change derivative^[i.val] (y j) = 0
      have hj : j.val ≠ m := by have := i.isLt; omega
      rw [show y j = X^j.val from ite_eq_right hj]
      exact deriv_monomial_zero h
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    change derivative^[i.val] (y i) ≠ 0
    unfold y
    split
    · rename_i e; rwa [e]
    · exact deriv_diag _
  have flat := scalar_full_rank a y hs hw hω hi
  have hcol := almost_column (a (m+1)) (companion (m+1) a) (by rwa [ht]) flat
    (fun i => derivative^[i.val] f)
    (companion_solves (a := a) PCurvatureLinearODE.Transfer.expand derivative (two_eq he))
  have he' := he
  rw [Function.iterate_succ_apply'] at he'
  have hQn : Q ≠ 0 := fun e => hQ (by rw [e,Polynomial.coeff_zero])
  have halg := rank_one_integer hQn he' (shift hω m) (integral_jet hint (le_refl m))
  exact descend halg fun i hi => hcol ⟨i,Nat.lt_succ_of_le hi⟩

end D02Ordinary
#print axioms D02Ordinary.top_two_omega
