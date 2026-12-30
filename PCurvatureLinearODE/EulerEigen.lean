/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.AnyFieldRatio
public import PCurvatureLinearODE.Euler

@[expose] public section

/-! Solve an Euler factor over an arbitrary characteristic-zero field,
including at a singular center. The rational logarithmic derivative
witness is an explicit ratio of two powers of a shifted variable. -/
namespace D02Euler
open Polynomial PCurvatureLinearODE.Transfer
open scoped PowerSeries

variable {K : Type} [Field K] [CharZero K]

private lemma power_shift (t : K) (m : ℕ) :
    (X - C t) * derivative ((X - C t) ^ m) = (m : K[X]) * (X - C t)^m := by
  rw [derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,map_natCast]
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel,pow_succ]; ring

private lemma signed_power {b a : ℤ} (hb : b ≠ 0) :
    ∃ m n : ℕ, b.natAbs * a = b * ((m : ℤ) - (n : ℤ)) := by
  by_cases h : 0 ≤ b
  · exact ⟨a.toNat, (-a).toNat, by rw [Int.natCast_natAbs,abs_of_nonneg h,
      show (a.toNat : ℤ) - (-a).toNat = a by omega]⟩
  · exact ⟨(-a).toNat, a.toNat, by rw [Int.natCast_natAbs,abs_of_neg (by omega : b < 0),
      show ((-a).toNat : ℤ) - a.toNat = -a by omega]; ring⟩

theorem euler_eigen_algebraic {b a : ℤ} (hb : b ≠ 0) (t : K) {f : K⟦X⟧}
    (h : ((C (b : K) * (X - C t) : K[X]) : K⟦X⟧) * PowerSeries.derivative f =
      ((C (a : K) : K[X]) : K⟦X⟧) * f) : IsAlgebraic K[X] f := by
  have hq : C (b : K) * (X - C t) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hb)) (X_sub_C_ne_zero _)
  apply algebraic_of_log_ratio (Int.natAbs_pos.mpr hb) hq h
  obtain ⟨m,n,hm⟩ := signed_power (a := a) hb
  refine ⟨(X - C t)^m,(X - C t)^n, pow_ne_zero _ (X_sub_C_ne_zero _),
    pow_ne_zero _ (X_sub_C_ne_zero _),?_⟩
  have hc : (b.natAbs : K[X]) * C (a : K) =
      C (b : K) * ((m : K[X]) - n) := by
    have hm' := congrArg (C (R := K)) (congrArg (Int.castRingHom K) hm)
    simpa using hm'
  rw [hc]
  linear_combination -(C (b : K) * (X - C t)^n) * power_shift t m +
    (C (b : K) * (X - C t)^m) * power_shift t n

end D02Euler
