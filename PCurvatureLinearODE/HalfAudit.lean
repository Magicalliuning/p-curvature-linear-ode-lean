/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.HalfSolution
import PCurvatureLinearODE.EulerProof
import PCurvatureLinearODE.ChallengeAudit

/-!
The archived declaration named schwarz_tetrahedral_algebraic has
parameters (-1/12,5/12,1/2). Their absolute exponent differences are
(1/2,1/6,1/2), so the name does not identify the monodromy group.
The proof here includes this exact declaration as the specialization
m = 6 of a family with a half-integer difference at infinity.
-/
namespace D02Audit.Unconditional
open Polynomial D02Half D02Euler _root_.D02Audit.PCurvatureLinearODE
open scoped PowerSeries

theorem half_difference_algebraic (m : ℕ) (hm : 0 < m)
    (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧)
    (he : ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2*m) (-1) ((m : ℤ)-1) m i).map
          (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0) :
    IsAlgebraic L[X] y := by
  let x := PowerSeries.X + PowerSeries.C s
  let v := y + 2*(m : L⟦X⟧)*(1-x)*PowerSeries.derivative y
  have ex : E s X = x := by
    change ((taylor s (X.map (Int.castRingHom L)) : L[X]) : L⟦X⟧) = _
    simp [x]
  have dx : PowerSeries.derivative x = 1 := by simp [x]
  have ee (d : ℤ) : E s (C d) = (d : L⟦X⟧) := by rw [E_int,map_intCast]
  change ∑ i ∈ Finset.range 3, E s (hypergeomCoeff (2*m) (-1) ((m : ℤ)-1) m i) *
    PowerSeries.derivative^[i] y = 0 at he
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,hypergeomCoeff,
    Function.iterate_succ_apply,Function.iterate_zero_apply,map_mul,map_sub,map_one,ee,ex] at he
  push_cast at he
  refine P.algebraic (v := v) s hm ?_
  change P x m 1 y v
  constructor
  · unfold v
    rw [Nat.cast_one]
    ring
  · have hc : PowerSeries.derivative (2*(m : L⟦X⟧)) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := L)) m,← map_ofNat (PowerSeries.C (R := L)) 2,
        ← map_mul,PowerSeries.derivative_C]
    unfold v
    rw [map_add,Derivation.leibniz,Derivation.leibniz,hc,map_sub,dx,Nat.cast_one]
    simp only [smul_eq_mul,PowerSeries.derivative_one]
    linear_combination (1-x) * he

theorem schwarz_tetrahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 5 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  simpa using half_difference_algebraic 6 (by decide)

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.half_difference_algebraic
#print axioms D02Audit.Unconditional.schwarz_tetrahedral_algebraic
