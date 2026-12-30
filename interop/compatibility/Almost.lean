/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the flatness equivalence from constantterm/gln, commit
9924a353b78b2920c20fdf585ae0e302d6206451.
-/
module

import compatibility.Upstream
import PCurvature.Basic.ZeroCurvature

/-! Omega-integral fundamental families and the denominator estimates
for every column of the same system at an ordinary point. -/
open PCurvatureTheory Polynomial Matrix
open scoped PowerSeries

namespace D02Ordinary

variable {r : ℕ} {κ : Type}

theorem scaled_flat (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q.coeff 0 ≠ 0)
    (hflat : ∃ B, ∀ p ≥ B, Nat.Prime p → PCurvatureLinearODE.Transfer.ZeroCurvature q A p) :
    ∃ S : Sys ℚ (Fin r), S.q = q.map (Int.castRingHom ℚ) ∧
      S.A = A.map (Polynomial.map (Int.castRingHom ℚ)) ∧ S.Flat := by
  let φ := Int.castRingHom ℚ
  let S : Sys ℚ (Fin r) := ⟨q.map φ, A.map (Polynomial.map φ), by
    rw [coeff_map, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff φ φ.injective_int).mpr hq⟩
  obtain ⟨B,hB⟩ := hflat
  have ar (x : ℚ) : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).2 (.of_finite ℚ x)
  refine ⟨S,rfl,rfl,fun k => ⟨ar _,fun i j => ar _⟩,B.factorial,B.factorial_pos,?_⟩
  intro p hp i j k
  have dv : (p : ℤ) ∣ (B.factorial : ℤ)^p * (higher q A p i j).coeff k := by
    by_cases h : B ≤ p
    · rw [PCurvatureLinearODE.Transfer.higher_eq_upstream]
      exact dvd_mul_of_dvd_right (hB p h hp i j k) _
    · have he : (p : ℤ) ∣ (B.factorial : ℤ) := by
        exact_mod_cast Nat.dvd_factorial hp.pos (by omega : p ≤ B)
      exact dvd_mul_of_dvd_left (dvd_pow he hp.ne_zero) _
  obtain ⟨b,hb⟩ := dv
  refine ⟨φ b, intCast_mem (integralClosure ℤ ℚ) b, ?_⟩
  change (B.factorial : ℚ) ^ p * (higher (q.map φ) (A.map (Polynomial.map φ)) p i j).coeff k =
    (p : ℚ) * φ b
  rw [higher_map, Matrix.map_apply, coeff_map]
  simpa only [map_mul,map_pow,map_natCast] using congrArg φ hb

theorem almost_of_flat (S : Sys ℚ (Fin r)) (h : S.Flat) (Y : Matrix (Fin r) κ ℚ⟦X⟧)
    (hY : S.Solves Y) : ∀ i j, AlmostIntegral (Y i j) := by
  intro i j
  rw [hY.eq_fund_mul, Matrix.mul_apply]
  change _ ∈ AlmostIntegral.subring ℚ
  refine sum_mem fun k _ => ?_
  apply AlmostIntegral.mul ((Sys.flat_iff.mp h).2 i k)
  rw [Matrix.map_apply, Matrix.map_apply]
  let c := PowerSeries.constantCoeff (Y k j)
  have hc : AlmostIntegral ((Polynomial.C c : ℚ[X]) : ℚ⟦X⟧) :=
    AlmostIntegral.coe fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).2 (.of_finite ℚ _)
  simpa only [Polynomial.coe_C] using hc

theorem almost_column (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q.coeff 0 ≠ 0)
    (hflat : ∃ B, ∀ p ≥ B, Nat.Prime p → PCurvatureLinearODE.Transfer.ZeroCurvature q A p)
    (y : Fin r → ℚ⟦X⟧)
    (hy : ∀ i, PCurvatureLinearODE.Transfer.expand q * PowerSeries.derivative (y i) =
      ∑ k, PCurvatureLinearODE.Transfer.expand (A i k) * y k) :
    ∀ i, AlmostIntegral (y i) := by
  obtain ⟨S,hq',hA,h⟩ := scaled_flat q A hq hflat
  let Y : Matrix (Fin r) Unit ℚ⟦X⟧ := Matrix.of fun i _ => y i
  have hY : S.Solves Y := by
    rw [Sys.Solves,hq',hA]
    exact Matrix.ext fun i _ => hy i
  exact fun i => almost_of_flat S h Y hY i ()

end D02Ordinary
#print axioms D02Ordinary.scaled_flat
#print axioms D02Ordinary.almost_column
