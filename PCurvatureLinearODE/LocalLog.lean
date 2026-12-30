/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Logarithmic
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! Converting the integer prime threshold into a cofinite set of
prime ideals.  The nonzero leading coefficient and a single factorial
are the only bad-prime exclusions. -/

namespace PCurvatureLinearODE.Transfer
open Polynomial Filter NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

def RatioAt (P Q : (𝓞 K)[X]) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  let red := Ideal.Quotient.mk v.asIdeal
  Q.map red ≠ 0 ∧ HasLogRatio (P.map red) (Q.map red)

lemma large_characteristic (B : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (hv : (B.factorial : 𝓞 K) ∉ v.asIdeal) :
    ∃ p, B ≤ p ∧ Nat.Prime p ∧ (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let p := ringChar (𝓞 K ⧸ v.asIdeal)
  have hp0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := (ringChar.spec _ p).mpr dvd_rfl
  have hp : Nat.Prime p := by
    refine (CharP.char_is_prime_or_zero (𝓞 K ⧸ v.asIdeal) p).resolve_right ?_
    intro h
    have he : (Ideal.absNorm v.asIdeal : 𝓞 K ⧸ v.asIdeal) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.absNorm_mem v.asIdeal)
    have hd : p ∣ Ideal.absNorm v.asIdeal := ringChar.dvd he
    rw [h, zero_dvd_iff, Ideal.absNorm_eq_zero_iff] at hd
    exact v.ne_bot hd
  refine ⟨p,?_,hp,hp0⟩
  by_contra! h
  apply hv
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hp.pos h.le
  rw [hk,Nat.cast_mul,hp0,zero_mul]

theorem cofinite_log_of_flat (Q : (𝓞 K)[X]) (A : Matrix (Fin 1) (Fin 1) (𝓞 K)[X])
    (hQ : Q ≠ 0) (hf : ∃ B, ∀ p ≥ B, Nat.Prime p → ZeroCurvature Q A p) :
    ∀ᶠ v in cofinite, RatioAt (A 0 0) Q v := by
  obtain ⟨B,hB⟩ := hf
  let bad := Q.leadingCoeff * (B.factorial : 𝓞 K)
  have hbad : bad ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hQ)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B))
  have ev : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, bad ∉ v.asIdeal := by
    rw [Filter.eventually_cofinite]
    have hsp : Ideal.span {bad} ≠ 0 := by
      rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hbad
    refine (Ideal.finite_factors hsp).subset fun v hv => ?_
    change v.asIdeal ∣ Ideal.span {bad}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact of_not_not hv
  filter_upwards [ev] with v hv
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red := Ideal.Quotient.mk v.asIdeal
  obtain ⟨p,hp,hpr,hp0⟩ := large_characteristic B v
    (fun h => hv (v.asIdeal.mul_mem_left _ h))
  have hq : Q.map red ≠ 0 := by
    intro h
    have hc := congrArg (fun q : (𝓞 K ⧸ v.asIdeal)[X] => q.coeff Q.natDegree) h
    rw [coeff_map, coeff_zero] at hc
    exact hv (v.asIdeal.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.mp hc))
  refine ⟨hq, log_ratio_of_vanishing (Q.map red) (A.map (Polynomial.map red)) hq ⟨p,?_⟩⟩
  rw [higher_map, Matrix.map_apply]
  ext n
  rw [coeff_map, coeff_zero]
  obtain ⟨k,hk⟩ := hB p hp hpr 0 0 n
  rw [hk,map_mul,map_natCast,hp0,zero_mul]

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.cofinite_log_of_flat
