/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A differential field criterion for the normal equation obtained by a
rational covering. No choice of an algebraic d-th root is required.
-/
namespace D02Klein
variable {F R : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra R F]
variable [FaithfulSMul R F]

lemma log_power (D : Derivation ℤ F F) (z : F) (n : ℕ) :
    z * D (z^n) = (n : F)*D z*z^n := by
  rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ];ring

lemma constant_ratio (D : Derivation ℤ F F) (a b : F) (hb : b ≠ 0)
    (h : b*D a = a*D b) : D (a/b) = 0 := by
  have e : a = b*(a/b) := (mul_div_cancel₀ a hb).symm
  have he := congrArg D e
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  linear_combination h - b*he + D b*e

lemma alg_ratio (D : Derivation ℤ F F) (hc : ∀ z, D z = 0 → IsAlgebraic R z)
    {d : ℕ} (hd : 0 < d) {p z : F} (hp : p ≠ 0) (ha : IsAlgebraic R p)
    (h : (d : F)*p*D z = (d-1 : F)*D p*z) : IsAlgebraic R z := by
  by_cases hz : z = 0
  · exact hz.symm ▸ isAlgebraic_zero
  have hq : (p^d)*D (p*z^d) = p*z^d*D (p^d) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hz
    linear_combination (p^d*p)*log_power D z d + (p^d*z^d)*h - (z*z^d)*log_power D p d
  have hc' := hc _ (constant_ratio D _ _ (pow_ne_zero d hp) hq)
  have ha' := (ha.pow d).mul hc'
  rw [mul_div_cancel₀ _ (pow_ne_zero d hp)] at ha'
  exact IsAlgebraic.of_pow hd (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hp) ha ha')

theorem normal_algebraic (D : Derivation ℤ F F) (hc : ∀ z, D z = 0 → IsAlgebraic R z)
    {d : ℕ} (hd : 0 < d) {t p y : F} (ht : D t = 1) (hat : IsAlgebraic R t)
    (hp : p ≠ 0) (ha : IsAlgebraic R p)
    (he : (d : F)^2*p^2*D (D y) + 2*d*p*D p*D y +
      (d*p*D (D p) - (d-1 : F)*(D p)^2)*y = 0) : IsAlgebraic R y := by
  let b := (d : F)*p*D y + D p*y
  have hb : (d : F)*p*D b = (d-1 : F)*D p*b := by
    unfold b
    simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast]
    linear_combination he
  have hw : (d : F)*p*D (d*p*y-t*b) = (d-1 : F)*D p*(d*p*y-t*b) := by
    simp only [map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,ht]
    unfold b at hb ⊢
    linear_combination -t * hb
  have hy := (alg_ratio D hc hd hp ha hw).add (hat.mul (alg_ratio D hc hd hp ha hb))
  rw [sub_add_cancel] at hy
  have hdn : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hda : IsAlgebraic R (d : F) := by
    simpa only [map_natCast] using (isAlgebraic_algebraMap (A := F) (d : R))
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hdn hp)) (hda.mul ha) hy

end D02Klein
#print axioms D02Klein.log_power
#print axioms D02Klein.normal_algebraic
