/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.KleinCover

@[expose] public section

namespace D02Klein
open Polynomial
variable {F : Type} [Field F] [CharZero F]

lemma implicit (D : Derivation ℤ F F) {x p q p₁ q₁ a : F} {m n c k : ℕ}
    (hx : D x = 1) (hp : p ≠ 0) (hc : 0 < c) (h : c*(1-x)*p^n = k*q^m)
    (ep : D p = p₁*a) (eq : D q = q₁*a) :
    (x-1)*(m*p*q₁ - n*q*p₁)*a = p*q := by
  have h' := congrArg D h
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,
    Derivation.map_natCast,smul_eq_mul,hx] at h'
  have lp := log_power D p n
  have lq := log_power D q m
  rw [ep] at lp
  rw [eq] at lq
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne' : (c : F) ≠ 0) (pow_ne_zero n hp))
  linear_combination (p*q)*h' - (c*(1-x)*q)*lp + (k*p)*lq - (m*p*q₁*a)*h

theorem Cover.coordinate (A : Cover) (D : Derivation ℤ F F) {x t : F}
    (hx : D x = 1)
    (h : A.c*(1-x)*(aeval t A.U)^A.n = A.k*(aeval t A.V)^A.m) :
    let p := aeval t A.U
    let q := aeval t A.V
    p ≠ 0 ∧ q ≠ 0 ∧ ∃ L : F, L*D t = 1 ∧
      L^2*p^2*q^2 = A.k*x*(1-x)*q^A.m ∧
      L*p*q = (x-1)*(A.m*p*aeval t A.V.derivative - A.n*q*aeval t A.U.derivative) := by
  intro p q
  have hx1 : 1-x ≠ 0 := by
    intro e
    have e' := congrArg D e
    simp [hx] at e'
  have hc : (A.c : F) ≠ 0 := Nat.cast_ne_zero.mpr A.hc.ne'
  have hk : (A.k : F) ≠ 0 := Nat.cast_ne_zero.mpr A.hk.ne'
  change A.c*(1-x)*p^A.n = A.k*q^A.m at h
  have hp : p ≠ 0 := by
    intro e
    have hq' : q ≠ 0 := A.separate t e
    rw [e,zero_pow A.hn.ne',mul_zero] at h
    exact mul_ne_zero hk (pow_ne_zero _ hq') h.symm
  have hq : q ≠ 0 := by
    intro e
    rw [e,zero_pow A.hm.ne',mul_zero] at h
    exact mul_ne_zero (mul_ne_zero hc hx1) (pow_ne_zero _ hp) h
  let r := A.m*p*aeval t A.V.derivative - A.n*q*aeval t A.U.derivative
  let L := (x-1)*r/(p*q)
  have hs : L*p*q = (x-1)*r := by rw [mul_assoc];exact div_mul_cancel₀ _ (mul_ne_zero hp hq)
  have hd : (x-1)*r*D t = p*q := implicit D hx hp A.hc h
    (by rw [show p = aeval t A.U from rfl,Derivation.map_aeval,smul_eq_mul])
    (by rw [show q = aeval t A.V from rfl,Derivation.map_aeval,smul_eq_mul])
  have hl : L*D t = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hp hq)
    linear_combination (D t)*hs + hd
  refine ⟨hp,hq,L,hl,?_,hs⟩
  have hj : r^2 + A.k*q^A.m = A.c*p^A.n := by
    simpa only [map_pow,map_add,map_sub,map_mul,map_natCast] using congrArg (aeval t) A.jac
  linear_combination (L*p*q+(x-1)*r)*hs + (x-1)^2*hj + (1-x)*h

end D02Klein
