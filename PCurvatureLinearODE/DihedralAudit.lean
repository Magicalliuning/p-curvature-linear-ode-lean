/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.DihedralSystem
import PCurvatureLinearODE.QuadraticAlgebraic
import PCurvatureLinearODE.ChallengeAudit

/-! Direct proof for the entire dihedral family. No hypothesis on
the expansion center or on the p-curvature of the equation. -/
namespace D02Audit.Unconditional
open Polynomial D02Quadratic D02Euler _root_.D02Audit.PCurvatureLinearODE
open scoped PowerSeries

theorem schwarz_dihedral_algebraic
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hnd : ¬ ((b : ℤ) ∣ 2 * a)) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2 * b) (2 * a) (-(2 * a)) b i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  intro L _ _ s y he
  have ha : a ≠ 0 := fun h => hnd (by rw [h,mul_zero]; exact dvd_zero _)
  let x := E s X
  let t := 2*x-1
  have ex : x = PowerSeries.X + PowerSeries.C s := by
    change ((taylor s (X.map (Int.castRingHom L)) : L[X]) : L⟦X⟧) = _
    simp
  have ht : PowerSeries.derivative t = 2 := by simp [t,ex,two_mul,one_add_one_eq_two]
  have hta : IsAlgebraic L[X] t := by
    have et : t = (((X + C s) + (X + C s) - 1 : L[X]) : L⟦X⟧) := by
      simp only [t,ex,two_mul,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_sub,Polynomial.coe_one]
    rw [et]
    generalize ((X + C s) + (X + C s) - 1 : L[X]) = p
    simpa [PowerSeries.algebraMap_apply'] using (isAlgebraic_algebraMap (A := L⟦X⟧) p)
  change ∑ i ∈ Finset.range 3, E s (hypergeomCoeff (2*b) (2*a) (-(2*a)) b i) *
    PowerSeries.derivative^[i] y = 0 at he
  have ee (d : ℤ) : E s (C d) = (d : L⟦X⟧) := by rw [E_int,map_intCast]
  have eq : (b : L⟦X⟧)^2 * D t * PowerSeries.derivative (PowerSeries.derivative y) =
      (2 * (a : L⟦X⟧))^2 * y - 2*(b : L⟦X⟧)^2*t * PowerSeries.derivative y := by
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,hypergeomCoeff,
      Function.iterate_succ_apply,Function.iterate_zero_apply,map_mul,map_sub,map_one,ee] at he
    push_cast at he
    unfold D t x
    linear_combination -he
  obtain ⟨r,v,hp,hr⟩ := system_of_scalar a b hb ha eq
  exact hp.rational ht hta a b hb hr

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.schwarz_dihedral_algebraic
