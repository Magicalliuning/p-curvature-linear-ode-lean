/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.KleinNormal

/-! The derivative and potential identities for a three-point covering. -/
namespace D02Klein
variable {F : Type} [Field F] [CharZero F]
variable {x p q L : F} {d m n k : ℕ}

theorem differential_identity (D : Derivation ℤ F F) (hx : D x = L)
    (hp : p ≠ 0) (hq : q ≠ 0) (hl : L ≠ 0)
    (h : L^2*p^2*q^2 = k*x*(1-x)*q^m) :
    2*x*(1-x)*q*(D L*p + L*D p) - ((m : F)-2)*x*(1-x)*L*p*D q -
      (1-2*x)*L^2*p*q = 0 := by
  have h' := congrArg D h
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, Derivation.map_natCast,
    smul_eq_mul,hx] at h'
  have hp2 := log_power D p 2
  have hq2 := log_power D q 2
  have hl2 := log_power D L 2
  rw [Nat.cast_ofNat] at hp2 hq2 hl2
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 hp))
    (pow_ne_zero 2 hq))
  linear_combination
    (L*p*x*(1-x)*q) * h' -
    (p^3*x*(1-x)*q^3) * hl2 -
    (L^3*x*(1-x)*q^3) * hp2 -
    (L^3*p^3*x*(1-x)) * hq2 +
    (L*p*k*x^2*(1-x)^2) * log_power D q m -
    (L*p*((1-2*x)*L*q + m*x*(1-x)*D q)) * h

theorem first_coefficient (D : Derivation ℤ F F) (hx : D x = L)
    (hp : p ≠ 0) (hq : q ≠ 0) (hl : L ≠ 0) (hm : 0 < m)
    (h : L^2*p^2*q^2 = k*x*(1-x)*q^m)
    (hs : L*p*q = (x-1)*(m*p*D q - n*q*D p))
    (hrel : (d : F)*(2*(m : F) - ((m : F)-2)*n) = 4*m) :
    2*(d : F)*n*x*(1-x)*p*D L + 4*(n : F)*x*(1-x)*L*D p =
      ((d : F)*n - 2*((d : F)-2+d*n)*x)*p*L^2 := by
  have h1 := differential_identity D hx hp hq hl h
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : F) ≠ 0) hq)
  linear_combination ((d : F)*n*m)*h1 + ((d : F)*n*((m : F)-2)*x*L)*hs -
    (n*x*(1-x)*L*D p*q - x*p*L^2*q)*hrel

theorem second_coefficient (D : Derivation ℤ F F) (hq : q ≠ 0)
    (h : L^2*p^2*q^2 = k*x*(1-x)*q^m)
    (hh : (n : F)^2 * (d*p*D (D p) - (d-1 : F)*(D p)^2)*q^2 =
      (d-1 : F)*k*q^m) :
    (n : F)^2*x*(1-x)*(d*p*D (D p) - (d-1 : F)*(D p)^2) =
      (d-1 : F)*p^2*L^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  linear_combination (x*(1-x))*hh - (d-1 : F)*h

theorem pullback (D : Derivation ℤ F F) (hx : D x = L)
    (hx0 : x ≠ 0) (hx1 : 1-x ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hl : L ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (h : L^2*p^2*q^2 = k*x*(1-x)*q^m)
    (hs : L*p*q = (x-1)*(m*p*D q - n*q*D p))
    (hrel : (d : F)*(2*(m : F) - ((m : F)-2)*n) = 4*m)
    (hh : (n : F)^2 * (d*p*D (D p) - (d-1 : F)*(D p)^2)*q^2 =
      (d-1 : F)*k*q^m)
    {y y1 y2 : F} (hy : D y = L*y1) (hy1 : D y1 = L*y2)
    (he : 2*(d*n : F)^2*x*(1-x)*y2 + (d : F)*n*((d : F)*n-2*((d : F)-2+d*n)*x)*y1 + 2*(d-1 : F)*y = 0) :
    (d : F)^2*p^2*D (D y) + 2*d*p*D p*D y +
      (d*p*D (D p) - (d-1 : F)*(D p)^2)*y = 0 := by
  have h1 := first_coefficient D hx hp hq hl hm h hs hrel
  have h2 := second_coefficient D hq h hh
  rw [hy,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hy1]
  apply mul_left_cancel₀ (show 2*(n : F)^2*x*(1-x) ≠ 0 from
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))) hx0) hx1)
  linear_combination (p^2*L^2)*he + ((d : F)*n*p*y1)*h1 + (2*y)*h2

end D02Klein
#print axioms D02Klein.differential_identity
#print axioms D02Klein.pullback
