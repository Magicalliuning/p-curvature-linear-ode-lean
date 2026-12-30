/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Clearing
import PCurvatureLinearODE.System

noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries

theorem linear_lam_litt_full_rank_system_omega (hGK : SystemCriterion) {r : ℕ}
    (q : ℚ[X]) (hq : q ≠ 0) (A : Matrix (Fin r) (Fin r) ℚ[X])
    (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧) (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, (q : ℚ⟦X⟧) * PowerSeries.derivative (Y i j) =
      ∑ l, (A i l : ℚ⟦X⟧) * Y l j)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hint : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j)))
    (L : Type) [Field L] [CharZero L] (s : L) (y : Fin r → L⟦X⟧)
    (hy : ∀ i, (taylor s (q.map (Rat.castHom L)) : L⟦X⟧) * PowerSeries.derivative (y i) =
      ∑ l, (taylor s ((A i l).map (Rat.castHom L)) : L⟦X⟧) * y l) :
    ∀ i, IsAlgebraic L[X] (y i) := by
  let P : Option (Fin r × Fin r) → ℚ[X]
    | none => q
    | some ij => A ij.1 ij.2
  obtain ⟨d,hd,g,hg⟩ := clear_family P
  let B := Matrix.of fun i j : Fin r => g (some (i,j))
  have hq' : (g none).map (Int.castRingHom ℚ) = C (d : ℚ) * q := hg none
  have hB (i j : Fin r) : (B i j).map (Int.castRingHom ℚ) = C (d : ℚ) * A i j :=
    hg (some (i,j))
  have hn : g none ≠ 0 := by
    intro he
    rw [he, Polynomial.map_zero] at hq'
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hd)) hq hq'.symm
  have hs (i j) : expand (g none) * PowerSeries.derivative (Y i j) =
      ∑ l, expand (B i l) * Y l j := by
    change ((g none).map (Int.castRingHom ℚ) : ℚ⟦X⟧) * _ =
      ∑ l, ((B i l).map (Int.castRingHom ℚ) : ℚ⟦X⟧) * Y l j
    simp only [hq', hB, Polynomial.coe_mul, mul_assoc, ← Finset.mul_sum, hsol]
  have flat := zero_curvature_of_fundamental_matrix (g none) B Y hdet hs hω hint
  refine integer_system hGK (g none) B hn flat L s y fun i => ?_
  have lift (u : ℤ[X]) (v : ℚ[X]) (h : u.map (Int.castRingHom ℚ) = C (d : ℚ) * v) :
      (taylor s (u.map (Int.castRingHom L)) : L⟦X⟧) =
      PowerSeries.C (d : L) * (taylor s (v.map (Rat.castHom L)) : L⟦X⟧) := by
    have hm : u.map (Int.castRingHom L) = (u.map (Int.castRingHom ℚ)).map (Rat.castHom L) := by
      rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    rw [hm, h, Polynomial.map_mul, Polynomial.map_C, taylor_mul, taylor_C,
      Polynomial.coe_mul, Polynomial.coe_C, map_intCast]
  simp only [lift _ _ hq', fun l => lift _ _ (hB i l), mul_assoc, ← Finset.mul_sum, hy]

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_full_rank_system_omega
