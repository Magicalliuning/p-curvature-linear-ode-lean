/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import compatibility.GaussInterlacingAudit
import PCurvatureLinearODE.GaussModPConverse

/-!
Unconditional closure of D02 statement #12 (`hypergeometric_algebraic_of_mod_p_truncations`)
with the exact signature of `ChallengeAudit`, without assuming `ScalarForm` or `Grothendieck`.
-/
noncomputable section
namespace D02Audit.Unconditional
open Polynomial D02Gauss _root_.D02Audit.PCurvatureLinearODE
open scoped PowerSeries

/-- **Unconditional D02 #12 (`hypergeometric_algebraic_of_mod_p_truncations`)**:
Exact signature of `D02Audit.PCurvatureLinearODE.hypergeometric_algebraic_of_mod_p_truncations`
with `ScalarForm` removed completely. -/
theorem hypergeometric_algebraic_of_mod_p_truncations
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
  have hmod' : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (_root_.PCurvatureLinearODE.hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0 := by
    obtain ⟨p₀, hp₀⟩ := hmod
    refine ⟨p₀, fun p hge hp => ?_⟩
    obtain ⟨y, hw, hsol⟩ := hp₀ p hge hp
    refine ⟨y, hw, fun j => ?_⟩
    have heq : ∀ i, _root_.PCurvatureLinearODE.hypergeomCoeff D A B C i = hypergeomCoeff D A B C i := by
      intro i; rcases i with _ | _ | _ | n <;> rfl
    simpa only [heq] using hsol j
  exact hypergeom_series_of_allHypergeomAlg hD (allHypergeomAlg_of_mod_p_sols hD A B C hmod')

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.hypergeometric_algebraic_of_mod_p_truncations
