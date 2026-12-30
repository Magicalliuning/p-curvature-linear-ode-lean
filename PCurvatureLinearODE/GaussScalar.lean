/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.

ScalarCriterion restates PCurvatureTheory.ScalarForm from constantterm/gln,
PCurvature/EquivalentForms/Variants.lean, commit
9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
The local name avoids a clash when importing PCurvature.Main.
-/
import PCurvatureLinearODE.Interlacing
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Conditional corollaries. The scalar p-curvature criterion is an explicit
argument, never introduced as an axiom. -/
open Polynomial
open scoped PowerSeries
namespace PCurvatureLinearODE

def ScalarCriterion : Prop :=
  ∀ (r : ℕ) (a : ℕ → ℤ[X]), a r ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => Polynomial.derivative^[i] (y j)).det ≠ 0) ∧
      ∀ j, ∑ i ∈ .range (r + 1), (a i).map (Int.castRingHom (ZMod p)) * Polynomial.derivative^[i] (y j) = 0) →
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ .range (r + 1), (taylor s ((a i).map (Int.castRingHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0 → IsAlgebraic L[X] y

theorem hypergeometric_algebraic_of_mod_p_truncations
    (hSF : ScalarCriterion)
    (D : ℕ) (hD : 0 < D) (A B C : ℤ)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  have ha2 : hypergeomCoeff D A B C 2 ≠ 0 := by
    have h₁ : (1 : ℤ[X]) - X ≠ 0 := by
      intro h
      have he := congrArg (Polynomial.eval (0 : ℤ)) h
      simp at he
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hD.ne')))
      (mul_ne_zero X_ne_zero h₁)
  exact hSF 2 (hypergeomCoeff D A B C) ha2 hmod

theorem gauss_hypergeometric_interlacing_algebraic
    (hSF : ScalarCriterion)
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  have hD_pos : 0 < D := by have := hI.1; omega
  obtain ⟨p₀, hp₀⟩ := hypergeom_mod_p_basis_of_interlacing D A B C hI
  exact hypergeometric_algebraic_of_mod_p_truncations hSF D hD_pos A B C
    ⟨p₀, fun p hge hp => let ⟨y, hdet, hsol⟩ := hp₀ p hge hp; ⟨y, Or.inr hdet, hsol⟩⟩

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.hypergeometric_algebraic_of_mod_p_truncations
#print axioms PCurvatureLinearODE.gauss_hypergeometric_interlacing_algebraic
