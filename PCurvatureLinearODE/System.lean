/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.

SystemCriterion restates constantterm/gln, PCurvature/Statement.lean,
commit 9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0).
The integer specialization follows the base change in that repository's
PCurvature/EquivalentForms/Variants.lean.
-/
import PCurvatureLinearODE.Companion
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-! The algebraicity results have an explicit system criterion as input.
The passage to the ring of integers does not need this input. -/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial NumberField
open scoped PowerSeries

def SystemCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let e (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, e q * PowerSeries.derivative (R := L) (y i) = ∑ j, e (A i j) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)

variable {r : ℕ}

theorem curvature_base_change (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X]) {p : ℕ}
    (hp : ZeroCurvature q A p) :
    ZeroCurvature (q.map (Int.castRingHom (𝓞 ℚ)))
      (A.map (Polynomial.map (Int.castRingHom (𝓞 ℚ)))) p := by
  intro i j k
  rw [higher_map, Matrix.map_apply, coeff_map]
  simpa using map_dvd (Int.castRingHom (𝓞 ℚ)) (hp i j k)

theorem zeroCurvature_of_omegaIntegral_system
    (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧) (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, (q.map (Int.castRingHom ℚ) : ℚ⟦X⟧) * PowerSeries.derivative (Y i j) =
      ∑ l, ((A i l).map (Int.castRingHom ℚ) : ℚ⟦X⟧) * Y l j)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hint : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p →
      ZeroCurvature (q.map (Int.castRingHom (𝓞 ℚ)))
        (A.map (Polynomial.map (Int.castRingHom (𝓞 ℚ)))) p := by
  obtain ⟨p₀,h⟩ := zero_curvature_of_fundamental_matrix q A Y hdet hsol hω hint
  exact ⟨p₀, fun p hp hpr => curvature_base_change q A (h p hp hpr)⟩

theorem integer_system (hGK : SystemCriterion)
    (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X]) (hq : q ≠ 0)
    (hflat : ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ZeroCurvature q A p)
    (L : Type) [Field L] [CharZero L] (a : L) (y : Fin r → L⟦X⟧)
    (hy : ∀ i, (taylor a (q.map (Int.castRingHom L)) : L⟦X⟧) * PowerSeries.derivative (y i) =
      ∑ j, (taylor a ((A i j).map (Int.castRingHom L)) : L⟦X⟧) * y j) :
    ∀ i, IsAlgebraic L[X] (y i) := by
  obtain ⟨p₀,h⟩ := hflat
  refine hGK ℚ r (q.map (Int.castRingHom _)) (A.map (Polynomial.map (Int.castRingHom _)))
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hq)
    ⟨p₀, fun p hp hpr => curvature_base_change q A (h p hp hpr)⟩ L a y ?_
  simpa only [Matrix.map_apply, map_map, RingHom.eq_intCast' (RingHom.comp _ _)] using hy

theorem integer_scalar (hGK : SystemCriterion) (a : ℕ → ℤ[X]) (ha : a r ≠ 0)
    (hflat : ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ZeroCurvature (a r) (companion r a) p)
    (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧)
    (hy : ∑ i ∈ Finset.range (r+1),
      (taylor s ((a i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0) :
    IsAlgebraic L[X] y := by
  obtain rfl | hr := r.eq_zero_or_pos
  · obtain rfl : y = 0 := by simpa [Polynomial.map_eq_zero_iff (Int.castRingHom L).injective_int, ha] using hy
    exact isAlgebraic_zero
  refine integer_system hGK (a r) (companion r a) ha hflat L s
    (fun i => PowerSeries.derivative^[i.val] y) ?_ ⟨0,hr⟩
  exact companion_solves (a := a)
    (coeToPowerSeries.ringHom.comp ((taylorAlgHom s).toRingHom.comp (mapRingHom (Int.castRingHom L))))
    PowerSeries.derivative hy

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.zeroCurvature_of_omegaIntegral_system
#print axioms PCurvatureLinearODE.Transfer.integer_system
#print axioms PCurvatureLinearODE.Transfer.integer_scalar
