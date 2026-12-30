/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses ordinary-point uniqueness from constantterm/gln.
-/
module

import compatibility.Independent
import PCurvatureLinearODE.OrdinaryEquivalence

/-! An ordinary operator detects all constant relations by initial jets.
Only the other solutions have to be independent, as series over ℚ.
No hypothesis on a determinant, a jet, or the value of a solution is needed.
-/
namespace D02Ordinary
open PCurvatureLinearODE.Transfer PowerSeries PCurvatureTheory Matrix
open scoped Polynomial

variable {n : ℕ} {a : ℕ → ℚ[X]} {F : Fin n → ℚ⟦X⟧}

/-- Rational linear relations supported on the auxiliary solutions are trivial. -/
def FreeExcept (F : Fin n → ℚ⟦X⟧) (j : Fin n) : Prop :=
  ∀ v : Fin n → ℚ, v j = 0 → (∑ k, F k * C (v k)) = 0 → v = 0

theorem free_initial_jets (he : ∀ k, OrdinarySolution n a (F k))
    (j : Fin n) (h : FreeExcept F j) :
    IndependentExcept (Matrix.of fun i k : Fin n => derivative^[i.val] (F k)) j := by
  obtain ⟨d,hd,b,hb⟩ := clear_operator n a
  let φ := Int.castRingHom ℚ
  let S : Sys ℚ (Fin n) := ⟨(b n).map φ, (companion n b).map (Polynomial.map φ), by
    rw [hb n le_rfl, Polynomial.coeff_C_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) (he j).1⟩
  let Y := Matrix.of fun i k : Fin n => derivative^[i.val] (F k)
  have sy : S.Solves Y := Matrix.ext fun i k =>
    companion_solves (a := b) PCurvatureLinearODE.Transfer.expand derivative
      (clear_at_zero hb (F k) (he k).2) i
  intro v hv hm
  apply h v hv
  have hz : ((Y.map constantCoeff).map C) *ᵥ (fun k => C (v k)) = 0 := by
    funext i
    change (Y.map constantCoeff) *ᵥ v = 0 at hm
    have e := congrArg (C (R := ℚ)) (congrFun hm i)
    simpa [Matrix.mulVec,dotProduct,map_sum] using e
  have rel : Y *ᵥ (fun k => C (v k)) = 0 := by
    rw [sy.eq_fund_mul,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  exact congrFun rel ⟨0,Nat.zero_lt_of_lt j.isLt⟩

theorem single_with_auxiliaries (he : ∀ k, OrdinarySolution n a (F k)) (j : Fin n)
    (h : FreeExcept F j) (known : ∀ k, k ≠ j → IsAlgebraic ℚ[X] (F k))
    (ω : Nat.Primes → ℤ) (hw : omegaSuperlinear ω ∧ omegaIntegral ω (coeff · (F j))) :
    IsAlgebraic ℚ[X] (F j) :=
  scalar_independent a (he j).1 F j (fun k => (he k).2) (free_initial_jets he j h)
    known ω hw.1 hw.2

theorem second_order {u f : ℚ⟦X⟧} (hf : OrdinarySolution 2 a f)
    (hu : OrdinarySolution 2 a u) (hne : u ≠ 0) (ha : IsAlgebraic ℚ[X] u)
    (ω : Nat.Primes → ℤ) (hw : omegaSuperlinear ω ∧ omegaIntegral ω (coeff · f)) :
    IsAlgebraic ℚ[X] f := by
  let y : Fin 2 → ℚ⟦X⟧ := fun i => if i = 0 then f else u
  have hy : ∀ k, OrdinarySolution 2 a (y k) := by
    intro k
    unfold y
    split
    · exact hf
    · exact hu
  have hi : FreeExcept y 0 := by
    intro v hv h
    rw [Fin.sum_univ_two] at h
    have eq : u * C (v 1) = 0 := by simpa [y,hv] using h
    have hv1 : v 1 = 0 := PowerSeries.C_injective
      (((mul_eq_zero.mp eq).resolve_left hne).trans (map_zero _).symm)
    funext i
    fin_cases i
    · exact hv
    · exact hv1
  exact single_with_auxiliaries hy 0 hi (fun k hk => by simpa [y,hk] using ha) ω hw

theorem second_order_rhs {u f : ℚ⟦X⟧} {g : MvRatFunc (Fin 3) ℚ}
    (hf : IsSolutionOfAlgebraicODE 2 f g) (hl : IsLinearHomogeneousRHS 2 g)
    (hu : IsSolutionOfAlgebraicODE 2 u g) (hne : u ≠ 0) (ha : IsAlgebraic ℚ[X] u)
    (ω : Nat.Primes → ℤ) (hw : omegaSuperlinear ω ∧ omegaIntegral ω (coeff · f)) :
    IsAlgebraic ℚ[X] f := by
  obtain ⟨a,h0,hsol⟩ := common_ordinary_operator hf hl
  exact second_order (a := a) ⟨h0,hsol f hf⟩ ⟨h0,hsol u hu⟩ hne ha ω hw

end D02Ordinary

#print axioms D02Ordinary.free_initial_jets
#print axioms D02Ordinary.single_with_auxiliaries
#print axioms D02Ordinary.second_order
#print axioms D02Ordinary.second_order_rhs
