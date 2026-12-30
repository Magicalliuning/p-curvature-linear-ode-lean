/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.QuadraticAlgebraic
import PCurvatureLinearODE.EulerEigen

/-!
A second quadratic addition law, for the hypergeometric parameters
(-1/(2m), (m-1)/(2m), 1/2). Differentiation on the quadratic cover is
expressed entirely in the power series ring. The parameter n is the
numerator of the exponent n/m.
-/
noncomputable section
namespace D02Half
open PowerSeries
open scoped Polynomial
variable {K : Type} [Field K] [CharZero K]
variable {x u v w z : K⟦X⟧} {m n l : ℕ}

def P (x : K⟦X⟧) (m n : ℕ) (u v : K⟦X⟧) : Prop :=
  2*(m : K⟦X⟧)*(1-x)*derivative u = n*(v-u) ∧
  2*(m : K⟦X⟧)*x*(1-x)*derivative v = n*(u-x*v) - m*(1-x)*v

def N (x u v : K⟦X⟧) := u^2 - x*v^2

def pw (x u v : K⟦X⟧) : ℕ → K⟦X⟧ × K⟦X⟧
  | 0 => (1,0)
  | k+1 =>
    let t := pw x u v k
    (t.1*u + x*t.2*v, t.1*v + t.2*u)

theorem P.mul (hx : derivative x = 1) (h : P x m n u v) (k : P x m l w z) :
    P x m (n+l) (u*w + x*v*z) (u*z+v*w) := by
  constructor
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,hx,Nat.cast_add]
    linear_combination w * h.1 + u * k.1 + z * h.2 + v * k.2
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,Nat.cast_add]
    linear_combination (x*z) * h.1 + (x*v) * k.1 + w * h.2 + u * k.2

theorem P.power (hx : derivative x = 1) (h : P x m 1 u v) (k : ℕ) :
    P x m k (pw x u v k).1 (pw x u v k).2 := by
  induction k with
  | zero => simp [P,pw]
  | succ k ih => exact P.mul hx ih h

theorem P.norm_eq (hx : derivative x = 1) (h : P x m n u v) :
    (m : K⟦X⟧)*(1-x)*derivative (N x u v) = -(n : K⟦X⟧) * N x u v := by
  unfold N
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,derivative_pow,derivative_pow]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination u*h.1 - v*h.2

lemma trace_recurrence (k : ℕ) : (pw x u v (k+2)).1 =
    2*u*(pw x u v (k+1)).1 - N x u v*(pw x u v k).1 := by
  simp only [pw,N]
  ring

theorem P.trace_eq (hx : derivative x = 1) (h : P x m m u v) :
    (m : K⟦X⟧)*(1-x)*derivative (u-x*v) = -(m : K⟦X⟧) * (u-x*v) := by
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx]
  apply mul_left_cancel₀ (show (2 : K⟦X⟧) ≠ 0 by
    rw [← map_ofNat (C (R := K)) 2]
    exact fun e => two_ne_zero (C_injective (e.trans (map_zero _).symm)))
  linear_combination h.1 - h.2

end D02Half
#print axioms D02Half.P.mul
#print axioms D02Half.P.norm_eq
#print axioms D02Half.P.trace_eq
#print axioms D02Half.P.power
