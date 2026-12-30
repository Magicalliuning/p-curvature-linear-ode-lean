/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.QuadraticDescent

/-!
Cancellation of an integral frequency by an explicitly constructed unit
of norm one. Combining this with the polynomial descent proves the result
for rational frequencies, without dividing by the discriminant.
-/
noncomputable section
namespace D02Quadratic
open PowerSeries
open scoped Polynomial
variable {K : Type} [Field K] [CharZero K]
variable {t u v w z r : K⟦X⟧}

local instance : FaithfulSMul K[X] K⟦X⟧ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y h => by
    simpa [PowerSeries.algebraMap_apply'] using h

def alg (K : Type) [Field K] [CharZero K] := Subalgebra.algebraicClosure K[X] K⟦X⟧

lemma constant_alg (c : K) : C c ∈ alg K := by
  rw [← Polynomial.coe_C]
  simpa [PowerSeries.algebraMap_apply'] using (alg K).algebraMap_mem (Polynomial.C c)

theorem Pair.cancel (ht : derivative t = 2) (h : Pair t r u v)
    (k : Pair t (-r) w z) (hn : norm t w z = 1) (hw : w ∈ alg K) :
    IsAlgebraic K[X] u := by
  obtain ⟨c,hc⟩ := h.conserved ht
  have h0 := (Pair.mul ht h k).1
  simp only [add_neg_cancel,zero_mul] at h0
  obtain ⟨d,hd⟩ := D02Euler.proportional_of_wronskian (u := u*w + D t*v*z)
    (one_ne_zero : (1 : K⟦X⟧) ≠ 0) (by simp [h0])
  rw [mul_one] at hd
  have e : (u - C d*w)^2 = ((C d)^2 - C c) * (w^2 - 1) := by
    rw [← hc,← hd]
    unfold norm at hn ⊢
    linear_combination -D t * v^2 * hn
  have ha : IsAlgebraic K[X] ((u - C d*w)^2) := by
    rw [e]
    exact (alg K).mul_mem ((alg K).sub_mem ((alg K).pow_mem (constant_alg d) _) (constant_alg c))
      ((alg K).sub_mem ((alg K).pow_mem hw _) (alg K).one_mem)
  have hh := (alg K).add_mem (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
    ((alg K).mul_mem (constant_alg d) hw)
  rw [sub_add_cancel] at hh
  exact hh

theorem integer_witness (ht : derivative t = 2) (ha : IsAlgebraic K[X] t)
    (a : ℤ) : ∃ w z, Pair t (-(2*a)) w z ∧ norm t w z = 1 ∧ w ∈ alg K := by
  have build (ε : K⟦X⟧) (he : ε^2 = 1) (he' : derivative ε = 0) (n : ℕ) :
      ∃ w z, Pair t (n*(2*ε)) w z ∧ norm t w z = 1 ∧ w ∈ alg K := by
    have h : Pair t (2*ε) t ε := by
      constructor
      · rw [ht, mul_assoc, ← sq, he,mul_one]
      · rw [he']; ring
    have hn : norm t t ε = 1 := by unfold norm D;rw [he];ring
    refine ⟨_,_,Pair.power ht h n,norm_power hn n,?_⟩
    rw [← dickson_eval (1 : K) (hn.trans (map_one _).symm)]
    have palg (p : K[X][X]) : Polynomial.aeval t p ∈ alg K := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add];exact (alg K).add_mem hp hq
      | monomial i x =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
          Polynomial.aeval_C,Polynomial.aeval_X]
        exact (alg K).mul_mem ((alg K).algebraMap_mem x) ((alg K).pow_mem ha _)
    exact palg _
  cases a with
  | ofNat n =>
    change ∃ w z, Pair t (-(2 * ((n : ℤ) : K⟦X⟧))) w z ∧ norm t w z = 1 ∧ w ∈ alg K
    rw [show -(2 * ((n : ℤ) : K⟦X⟧)) = n * (2 * (-1 : K⟦X⟧)) by push_cast;ring]
    exact build (-1) (by simp) (by simp) n
  | negSucc n =>
    rw [show -(2 * ((Int.negSucc n : ℤ) : K⟦X⟧)) = ((n+1 : ℕ) : K⟦X⟧) * (2 * 1) by
      simp [Int.cast_negSucc];ring]
    exact build 1 (by simp) (by simp) (n+1)

theorem Pair.rational (ht : derivative t = 2) (ha : IsAlgebraic K[X] t)
    (h : Pair t r u v) (a : ℤ) (b : ℕ) (hb : 0 < b) (hr : (b : K⟦X⟧)*r = 2*a) :
    IsAlgebraic K[X] u := by
  obtain ⟨w,z,hp,hn,hw⟩ := integer_witness ht ha a
  have hh := Pair.power ht h b
  rw [hr] at hh
  exact Pair.descend ht h hb (Pair.cancel ht hh hp hn hw)

end D02Quadratic
#print axioms D02Quadratic.Pair.cancel
#print axioms D02Quadratic.integer_witness
#print axioms D02Quadratic.Pair.rational
