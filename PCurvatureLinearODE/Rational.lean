/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Clearing
import PCurvatureLinearODE.GaussScalar
import PCurvatureLinearODE.Companion
import Mathlib.RingTheory.Algebraic.Basic

noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries

variable {r : ℕ} {a : ℕ → ℚ[X]} {b : ℕ → ℤ[X]} {d : ℤ}

theorem clear_operator (r : ℕ) (a : ℕ → ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ b : ℕ → ℤ[X], ∀ i ≤ r,
      (b i).map (Int.castRingHom ℚ) = C (d : ℚ) * a i := by
  obtain ⟨D,hD,g,hg⟩ := clear_family fun i : Fin (r+1) => a i.val
  refine ⟨D,hD,fun i => if h : i < r+1 then g ⟨i,h⟩ else 0,fun i hi => ?_⟩
  simpa only [dite_eq_left (Nat.lt_succ_of_le hi)] using hg ⟨i, Nat.lt_succ_of_le hi⟩

theorem clear_ne (hd : d ≠ 0) (ha : a r ≠ 0)
    (hc : ∀ i ≤ r, (b i).map (Int.castRingHom ℚ) = C (d : ℚ) * a i) : b r ≠ 0 := by
  intro h
  have he := hc r le_rfl
  rw [h, Polynomial.map_zero] at he
  exact (mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hd)) ha) he.symm

theorem clear_at (hc : ∀ i ≤ r, (b i).map (Int.castRingHom ℚ) = C (d : ℚ) * a i)
    (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧)
    (hy : ∑ i ∈ Finset.range (r+1), (taylor s ((a i).map (Rat.castHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0) :
    ∑ i ∈ Finset.range (r+1), (taylor s ((b i).map (Int.castRingHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0 := by
  have h (i : ℕ) (hi : i ∈ Finset.range (r+1)) :
      (taylor s ((b i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y =
      (PowerSeries.C (d : L)) *
        ((taylor s ((a i).map (Rat.castHom L)) : L[X]) * PowerSeries.derivative^[i] y) := by
    have hm : (b i).map (Int.castRingHom L) =
        ((b i).map (Int.castRingHom ℚ)).map (Rat.castHom L) := by
      rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    rw [hm, hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Polynomial.map_mul, Polynomial.map_C]
    rw [taylor_mul, taylor_C, Polynomial.coe_mul, Polynomial.coe_C, map_intCast, mul_assoc]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, hy, mul_zero]

theorem clear_at_zero (hc : ∀ i ≤ r, (b i).map (Int.castRingHom ℚ) = C (d : ℚ) * a i)
    (f : ℚ⟦X⟧) (hf : ∑ i ∈ Finset.range (r+1), (a i : ℚ⟦X⟧) *
        PowerSeries.derivative^[i] f = 0) :
    ∑ i ∈ Finset.range (r+1), expand (b i) * PowerSeries.derivative^[i] f = 0 := by
  have h (i : ℕ) (hi : i ∈ Finset.range (r+1)) :
      expand (b i) * PowerSeries.derivative^[i] f =
      PowerSeries.C (d : ℚ) * ((a i : ℚ⟦X⟧) * PowerSeries.derivative^[i] f) := by
    change ((b i).map (Int.castRingHom ℚ) : ℚ⟦X⟧) * _ = _
    rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Polynomial.coe_mul,
      Polynomial.coe_C, mul_assoc]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, hf, mul_zero]

theorem rational_linear_ode_algebraic_of_mod_p_solutions
    (hSF : ScalarCriterion)
    (r : ℕ) (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (D : ℕ) (hD : 0 < D) (aZ : ℕ → ℤ[X])
    (hclear : ∀ i ≤ r, (aZ i).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * a i)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin r, ∑ i ∈ Finset.range (r + 1),
        (aZ i).map (Int.castRingHom (ZMod p)) * Polynomial.derivative^[i] (y j) = 0) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  have h : ∀ i ≤ r, (aZ i).map (Int.castRingHom ℚ) = C ((D : ℤ) : ℚ) * a i := by
    simpa only [Int.cast_natCast] using hclear
  have hd : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  exact fun L _ _ s y hy => hSF r aZ (clear_ne hd ha h) hmod L s y (clear_at h L s y hy)

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.clear_operator
#print axioms PCurvatureLinearODE.Transfer.clear_at_zero
#print axioms PCurvatureLinearODE.Transfer.rational_linear_ode_algebraic_of_mod_p_solutions
