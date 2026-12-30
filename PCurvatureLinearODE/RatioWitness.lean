/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Logarithmic
import Mathlib.RingTheory.PowerSeries.Order

/-!
A rational logarithmic derivative witness for a positive multiple of
the coefficient gives a polynomial annihilator of any formal solution,
including expansions where the denominator of the witness vanishes.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open PowerSeries
open scoped Polynomial

private theorem lowest_mul {k l : ℕ} {u v : ℚ⟦X⟧}
    (hu : ∀ i < k, coeff i u = 0) (hv : ∀ i < l, coeff i v = 0) :
    coeff (k+l) (u*v) = coeff k u * coeff l v := by
  rw [coeff_mul, Finset.sum_eq_single (k,l)]
  · intro a ha hne
    have he : a.1 + a.2 = k+l := Finset.mem_antidiagonal.mp ha
    by_cases hi : a.1 < k
    · rw [hu _ hi,zero_mul]
    have hj : a.2 < l := by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [hv _ hj,mul_zero]
  · exact fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem theta_coeff (u : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative u) = (k : ℚ) * coeff k u := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ,mul_comm]

private theorem wronskian_orders {u v : ℚ⟦X⟧} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : derivative u * v = u * derivative v) :
    u.order.toNat = v.order.toNat := by
  have e : X * derivative u * v = u * (X * derivative v) := by
    rw [mul_assoc,hw,mul_left_comm]
  have ee := congrArg (coeff (u.order.toNat + v.order.toNat)) e
  have hu₀ : ∀ i < u.order.toNat, coeff i u = 0 := fun i hi => coeff_of_lt_order_toNat i hi
  have hv₀ : ∀ i < v.order.toNat, coeff i v = 0 := fun i hi => coeff_of_lt_order_toNat i hi
  have hu₁ : ∀ i < u.order.toNat, coeff i (X * derivative u) = 0 :=
    fun i hi => by rw [theta_coeff,hu₀ i hi,mul_zero]
  have hv₁ : ∀ i < v.order.toNat, coeff i (X * derivative v) = 0 :=
    fun i hi => by rw [theta_coeff,hv₀ i hi,mul_zero]
  rw [lowest_mul hu₁ hv₀,lowest_mul hu₀ hv₁,theta_coeff,theta_coeff,
    mul_assoc,mul_left_comm (coeff _ u)] at ee
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero (coeff_order hu) (coeff_order hv)) ee

theorem proportional_of_wronskian {u v : ℚ⟦X⟧} (hv : v ≠ 0)
    (hw : derivative u * v = u * derivative v) : ∃ c : ℚ, u = C c * v := by
  let k := v.order.toNat
  let c := coeff k u / coeff k v
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra h
  have he : derivative (u - C c * v) * v = (u - C c * v) * derivative v := by
    simp
    linear_combination hw
  have hgt := coeff_order h
  rw [wronskian_orders h hv he, map_sub, coeff_C_mul] at hgt
  change coeff k u - c * coeff k v ≠ 0 at hgt
  exact hgt (by unfold c; rw [div_mul_cancel₀ _ (coeff_order hv),sub_self])

theorem algebraic_of_power_ratio {u : ℚ⟦X⟧} {A B : ℚ[X]} {N : ℕ}
    (hN : 0 < N) (hB : B ≠ 0) (he : u^N * (B : ℚ⟦X⟧) = (A : ℚ⟦X⟧)) :
    IsAlgebraic ℚ[X] u := by
  refine ⟨Polynomial.X^N * Polynomial.C B - Polynomial.C A,?_,?_⟩
  · intro h
    have hc := congrArg (fun q : Polynomial ℚ[X] => q.coeff N) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_zero] at hc
    exact hB (by simpa [hN.ne',Ne.symm hN.ne'] using hc)
  · simp only [map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    simpa [PowerSeries.algebraMap_apply'] using sub_eq_zero.mpr he

theorem algebraic_of_log_ratio {u : ℚ⟦X⟧} {P Q : ℚ[X]} {N : ℕ}
    (hN : 0 < N) (hQ : Q ≠ 0)
    (hu : (Q : ℚ⟦X⟧) * derivative u = (P : ℚ⟦X⟧) * u)
    (hr : HasLogRatio ((N : ℚ[X]) * P) Q) : IsAlgebraic ℚ[X] u := by
  obtain ⟨A,B,hA,hB,hab⟩ := hr
  have hq : (Q : ℚ⟦X⟧) ≠ 0 := fun h => hQ (Polynomial.coe_eq_zero_iff.mp h)
  have ha : (A : ℚ⟦X⟧) ≠ 0 := fun h => hA (Polynomial.coe_eq_zero_iff.mp h)
  have hp : (Q : ℚ⟦X⟧) * derivative (u^N) = N * (P : ℚ⟦X⟧) * u^N := by
    rw [derivative_pow]
    cases N with
    | zero => omega
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ]
      linear_combination ((n+1 : ℕ) : ℚ⟦X⟧) * u^n * hu
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hab
  simp only [map_mul,map_sub,map_natCast, Polynomial.coeToPowerSeries.ringHom_apply,
    ← derivative_coe] at h
  have he : derivative (u^N * (B : ℚ⟦X⟧)) * (A : ℚ⟦X⟧) =
      (u^N * (B : ℚ⟦X⟧)) * derivative (A : ℚ⟦X⟧) := by
    apply mul_left_cancel₀ hq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (A : ℚ⟦X⟧) * (B : ℚ⟦X⟧) * hp + u^N * h
  obtain ⟨c,hc⟩ := proportional_of_wronskian ha he
  exact algebraic_of_power_ratio (A := Polynomial.C c * A) hN hB (by simpa using hc)

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.proportional_of_wronskian
#print axioms PCurvatureLinearODE.Transfer.algebraic_of_power_ratio
#print axioms PCurvatureLinearODE.Transfer.algebraic_of_log_ratio
