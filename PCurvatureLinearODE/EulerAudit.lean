/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.ChallengeAudit
import PCurvatureLinearODE.EulerProof

namespace D02Audit.PCurvatureLinearODE
open Polynomial
open scoped PowerSeries

private theorem euler_coeff_agree (b c : ℤ) (r : ℕ) (a : Fin r → ℤ) :
    fuchsianEulerCoeff b c r a = _root_.PCurvatureLinearODE.fuchsianEulerCoeff b c r a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fuchsianEulerCoeff, _root_.PCurvatureLinearODE.fuchsianEulerCoeff, ih]
    funext i
    cases i <;> rfl

end D02Audit.PCurvatureLinearODE

namespace D02Audit.Unconditional
open Polynomial PCurvatureLinearODE
open scoped PowerSeries

theorem fuchsian_euler_algebraic
    (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((fuchsianEulerCoeff b c r a i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  by
  intro L _ _ s y h
  simp only [PCurvatureLinearODE.euler_coeff_agree] at h
  exact D02Euler.euler_split s b c hb r a hdist y h

end D02Audit.Unconditional

#print axioms D02Audit.Unconditional.fuchsian_euler_algebraic
