/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.QuadraticPair
public import PCurvatureLinearODE.EulerProof

@[expose] public section

namespace D02Quadratic
open PowerSeries D02Euler
open scoped Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem system_of_scalar {t y : K⟦X⟧} (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (ha : a ≠ 0)
    (he : (b : K⟦X⟧)^2 * D t * derivative (derivative y) =
      (2 * (a : K⟦X⟧))^2 * y - 2*(b : K⟦X⟧)^2*t * derivative y) :
    ∃ r v, Pair t r y v ∧ (b : K⟦X⟧) * r = 2*a := by
  let c : K := 2*a/b
  have hbk : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha)) hbk
  let r := C c
  let v := C c⁻¹ * derivative y
  have hr : (b : K⟦X⟧) * r = 2*a := by
    have h := congrArg (C (R := K)) (show (b : K)*c = 2*a by unfold c;field_simp)
    simpa only [map_mul,map_natCast,map_intCast,map_ofNat,r] using h
  have hrv : derivative y = r*v := by
    unfold r v
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  refine ⟨r,v,⟨hrv,?_⟩,hr⟩
  have hd : derivative (derivative y) = r * derivative v := by
    rw [hrv]
    simp [r]
  rw [hd,hrv,← hr] at he
  have hn0 : (b : K⟦X⟧) ≠ 0 := by
    rw [← map_natCast (C (R := K))]
    exact fun h => hbk (C_injective (h.trans (map_zero _).symm))
  have hn : (b : K⟦X⟧) ^ 2 * r ≠ 0 := mul_ne_zero
    (pow_ne_zero _ hn0) (by
      intro h
      exact hc (C_injective (h.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hn
  linear_combination he

end D02Quadratic
