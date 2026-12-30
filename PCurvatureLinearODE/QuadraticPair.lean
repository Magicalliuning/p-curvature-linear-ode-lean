/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.AnyFieldRatio
import Mathlib.RingTheory.Algebraic.Integral

/-!
An addition law for a quadratic differential system. Writing Δ=t²−1 and
t'=2 avoids adjoining a square root at the two singular centers. The
composition and norm identities are valid also when Δ has zero constant term.
-/
noncomputable section
namespace D02Quadratic
open PowerSeries
open scoped Polynomial
variable {K : Type} [Field K] [CharZero K]
variable {t r q u v w z : K⟦X⟧}

def D (t : K⟦X⟧) := t^2 - 1

def Pair (t r u v : K⟦X⟧) : Prop :=
  derivative u = r * v ∧ D t * derivative v = r * u - 2*t*v

def norm (t u v : K⟦X⟧) := u^2 - D t * v^2

def powers (t u v : K⟦X⟧) : ℕ → K⟦X⟧ × K⟦X⟧
  | 0 => (1,0)
  | k+1 =>
    let p := powers t u v k
    (p.1*u + D t*p.2*v, p.1*v + p.2*u)

lemma deriv_D (ht : derivative t = 2) : derivative (D t) = 4*t := by
  simp [D,derivative_pow,ht]
  <;> ring

theorem Pair.mul (ht : derivative t = 2) (h : Pair t r u v) (k : Pair t q w z) :
    Pair t (r+q) (u*w + D t*v*z) (u*z + v*w) := by
  constructor
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,deriv_D ht,h.1,k.1]
    linear_combination z * h.2 + v * k.2
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,h.1,k.1]
    linear_combination u * k.2 + w * h.2

theorem Pair.power (ht : derivative t = 2) (h : Pair t r u v) (k : ℕ) :
    Pair t (k*r) (powers t u v k).1 (powers t u v k).2 := by
  induction k with
  | zero => simp [Pair,powers]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact Pair.mul ht ih h

theorem Pair.conserved (ht : derivative t = 2) (h : Pair t r u v) :
    ∃ c : K, norm t u v = C c := by
  have he : derivative (norm t u v) = 0 := by
    unfold norm
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,deriv_D ht,derivative_pow,
      derivative_pow,h.1]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linear_combination -2 * v * h.2
  obtain ⟨c,hc⟩ := D02Euler.proportional_of_wronskian (u := norm t u v)
    (one_ne_zero : (1 : K⟦X⟧) ≠ 0) (by simp [he])
  exact ⟨c,by simpa using hc⟩

theorem norm_power (h : norm t u v = 1) (k : ℕ) :
    norm t (powers t u v k).1 (powers t u v k).2 = 1 := by
  induction k with
  | zero => simp [norm,powers]
  | succ k ih =>
    calc
      _ = norm t (powers t u v k).1 (powers t u v k).2 * norm t u v := by
        simp only [powers,norm]
        ring
      _ = 1 := by rw [ih,h,one_mul]

theorem trace_recurrence (k : ℕ) :
    (powers t u v (k+2)).1 =
      2*u*(powers t u v (k+1)).1 - norm t u v*(powers t u v k).1 := by
  simp only [powers,norm]
  ring

end D02Quadratic
#print axioms D02Quadratic.Pair.mul
#print axioms D02Quadratic.Pair.power
#print axioms D02Quadratic.Pair.conserved
#print axioms D02Quadratic.trace_recurrence
