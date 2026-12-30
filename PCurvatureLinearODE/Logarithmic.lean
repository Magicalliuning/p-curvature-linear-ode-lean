/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.System
import Mathlib.Algebra.Field.ZMod

/-!
A rank-one transfer to rational logarithmic derivatives in finite
characteristic. The last nonzero derivative numerator gives the exact
witness q^k/H_k, so no field extension or choice of ordinary point is needed.
-/
namespace PCurvatureLinearODE.Transfer
open Polynomial

def HasLogRatio {K : Type*} [CommRing K] (P Q : K[X]) : Prop :=
  ∃ U V : K[X], U ≠ 0 ∧ V ≠ 0 ∧
    P * (U * V) = Q * (derivative U * V - U * derivative V)

theorem log_ratio_of_vanishing {K : Type*} [Field K]
    (q : K[X]) (A : Matrix (Fin 1) (Fin 1) K[X]) (hq : q ≠ 0)
    (hex : ∃ n, higher q A n 0 0 = 0) :
    HasLogRatio (A 0 0) q := by
  classical
  let n := Nat.find hex
  have hn : higher q A n 0 0 = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro e
    rw [e] at hn
    simp [higher] at hn
  let k := n-1
  let H := higher q A k 0 0
  have hH : H ≠ 0 := Nat.find_min hex (show k < n by unfold k; omega)
  have step : q * derivative H - k * derivative q * H + H * A 0 0 = 0 := by
    have hk : higher q A (k+1) 0 0 = 0 := by rw [show k+1=n from by unfold k; omega,hn]
    rw [Fund.higher_succ_apply, Fin.sum_univ_one] at hk
    exact hk
  have hpow : q * derivative (q^k) = (k : K[X]) * derivative q * q^k := by
    rw [derivative_pow,map_natCast]
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel,pow_succ]
      ring
  refine ⟨q^k,H,pow_ne_zero _ hq,hH,?_⟩
  linear_combination q^k * step - H * hpow

theorem log_ratio_mod_prime {p : ℕ} [Fact p.Prime]
    (q : ℤ[X]) (A : Matrix (Fin 1) (Fin 1) ℤ[X])
    (hq : q.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hflat : ZeroCurvature q A p) :
    HasLogRatio ((A 0 0).map (Int.castRingHom (ZMod p))) (q.map (Int.castRingHom (ZMod p))) := by
  let φ := Int.castRingHom (ZMod p)
  refine log_ratio_of_vanishing (q.map φ) (A.map (Polynomial.map φ)) hq ⟨p,?_⟩
  rw [higher_map, Matrix.map_apply]
  ext n
  rw [coeff_map,coeff_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hflat 0 0 n)

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.log_ratio_of_vanishing
#print axioms PCurvatureLinearODE.Transfer.log_ratio_mod_prime
