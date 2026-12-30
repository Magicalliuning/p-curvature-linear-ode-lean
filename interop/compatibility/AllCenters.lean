/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the algebraic basis transfer of constantterm/gln 9924a353b78b.
-/
module

import compatibility.ScalarCompletion
import PCurvature.ReductionToIrreducible.AlgebraicBasis

/-!
The same completion argument gives algebraicity at every expansion center,
over any field of characteristic zero. It only requires omega integrality
of the missing column at the original center.
-/
open Polynomial PCurvatureTheory
open scoped PowerSeries
namespace D02Ordinary
open PCurvatureLinearODE.Transfer

theorem system_all_centers {r : ℕ} (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q.coeff 0 ≠ 0) (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧)
    (hne : Y.det ≠ 0)
    (he : ∀ i j, PCurvatureLinearODE.Transfer.expand q * PowerSeries.derivative (Y i j) =
      ∑ k, PCurvatureLinearODE.Transfer.expand (A i k) * Y k j)
    (j : Fin r) (known : ∀ i k, k ≠ j → IsAlgebraic ℚ[X] (Y i k))
    (ω : Nat.Primes → ℤ) (hs : omegaSuperlinear ω)
    (hi : ∀ i, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : Fin r → L⟦X⟧),
      (∀ i, (taylor s (q.map (Int.castRingHom L)) : L⟦X⟧) * PowerSeries.derivative (y i) =
        ∑ k, (taylor s ((A i k).map (Int.castRingHom L)) : L⟦X⟧) * y k) →
      ∀ i, IsAlgebraic L[X] (y i) := by
  have ha := ordinary_complete q A hq Y hne he j known ω hs hi
  let φ := Int.castRingHom ℚ
  have hb : AlgebraicBasis (q.map φ) (A.map (Polynomial.map φ)) := by
    refine algebraicBasis_of_series 0 hne ha ?_
    intro i k
    simp only [taylor_zero, Matrix.map_apply]
    exact he i k
  have hn : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective_int).mpr
    (fun h => hq (by rw [h,coeff_zero]))
  intro L _ _ s y hy
  refine hb.isAlgebraic (Rat.castHom L) s ?_ hn
  simpa only [Matrix.map_apply, Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)] using hy

theorem scalar_all_centers {r : ℕ} (a : ℕ → ℚ[X]) (ha : (a r).coeff 0 ≠ 0)
    (f : Fin r → ℚ⟦X⟧) (j : Fin r)
    (he : ∀ k, ∑ i ∈ Finset.range (r+1), (a i : ℚ⟦X⟧) * PowerSeries.derivative^[i] (f k) = 0)
    (hw : (Matrix.of fun i k : Fin r => PowerSeries.derivative^[i.val] (f k)).det ≠ 0)
    (hknown : ∀ k, k ≠ j → IsAlgebraic ℚ[X] (f k))
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (PowerSeries.coeff · (f j))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r+1), (taylor s ((a i).map (Rat.castHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0 → IsAlgebraic L[X] y := by
  obtain ⟨d,hd,b,hb⟩ := clear_operator r a
  have hq : (b r).coeff 0 ≠ 0 := by
    intro h
    have e := congrArg (fun p : ℚ[X] => p.coeff 0) (hb r le_rfl)
    rw [coeff_map,h,map_zero,coeff_C_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) ha e.symm
  let Y := Matrix.of fun i k : Fin r => PowerSeries.derivative^[i.val] (f k)
  have hk (k) (h : k ≠ j) (m : ℕ) : IsAlgebraic ℚ[X] (PowerSeries.derivative^[m] (f k)) := by
    induction m with
    | zero => exact hknown k h
    | succ m ih => rw [Function.iterate_succ_apply']; exact derivative_alg ih
  intro L _ _ s y hy
  refine system_all_centers (b r) (companion r b) hq Y hw
    (fun i k => companion_solves (a := b) PCurvatureLinearODE.Transfer.expand
      PowerSeries.derivative (clear_at_zero hb (f k) (he k)) i)
    j (fun i k h => hk k h i.val) _ (shift hω r) (fun i => integral_jet hint i.isLt.le)
    L s (fun i => PowerSeries.derivative^[i.val] y) ?_ ⟨0,Nat.zero_lt_of_lt j.isLt⟩
  exact companion_solves (a := b)
    (coeToPowerSeries.ringHom.comp ((taylorAlgHom s).toRingHom.comp (mapRingHom (Int.castRingHom L))))
    PowerSeries.derivative (clear_at hb L s y hy)

end D02Ordinary
#print axioms D02Ordinary.system_all_centers
#print axioms D02Ordinary.scalar_all_centers
