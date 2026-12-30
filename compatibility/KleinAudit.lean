/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import compatibility.KleinSeries
import PCurvatureLinearODE.KleinOcta
import PCurvatureLinearODE.KleinIcosa
import PCurvatureLinearODE.EulerProof
import PCurvatureLinearODE.ChallengeAudit

namespace D02Audit.Unconditional
open Polynomial D02Klein D02Euler _root_.D02Audit.PCurvatureLinearODE
open scoped PowerSeries

theorem schwarz_octahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 24 (-1) 7 12 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  intro L _ _ s y he
  have ex : E s X = PowerSeries.X + PowerSeries.C s := by
    change ((taylor s (X.map (Int.castRingHom L)) : L[X]) : L⟦X⟧) = _
    simp
  have ee (d : ℤ) : E s (C d) = (d : L⟦X⟧) := by rw [E_int,map_intCast]
  change ∑ i ∈ Finset.range 3, E s (hypergeomCoeff 24 (-1) 7 12 i) *
    PowerSeries.derivative^[i] y = 0 at he
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,hypergeomCoeff,
    Function.iterate_succ_apply,Function.iterate_zero_apply,map_mul,map_sub,map_one,ee,ex] at he
  push_cast at he
  apply octa.series s y
  dsimp only [octa]
  push_cast
  linear_combination 2 * he

theorem schwarz_icosahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 60 (-1) 11 30 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  intro L _ _ s y he
  have ex : E s X = PowerSeries.X + PowerSeries.C s := by
    change ((taylor s (X.map (Int.castRingHom L)) : L[X]) : L⟦X⟧) = _
    simp
  have ee (d : ℤ) : E s (C d) = (d : L⟦X⟧) := by rw [E_int,map_intCast]
  change ∑ i ∈ Finset.range 3, E s (hypergeomCoeff 60 (-1) 11 30 i) *
    PowerSeries.derivative^[i] y = 0 at he
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,hypergeomCoeff,
    Function.iterate_succ_apply,Function.iterate_zero_apply,map_mul,map_sub,map_one,ee,ex] at he
  push_cast at he
  apply icosa.series s y
  dsimp only [icosa]
  push_cast
  linear_combination 2 * he

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.schwarz_octahedral_algebraic
#print axioms D02Audit.Unconditional.schwarz_icosahedral_algebraic
