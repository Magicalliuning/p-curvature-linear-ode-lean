/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.HalfDescent

/-!
Power m turns the numerator 1 into m. In this last system the norm and
the combination U−xV both solve Euler equations. A quadratic identity
then descends to the original component. No condition on the center.
-/
noncomputable section
namespace D02Half
open PowerSeries
open scoped Polynomial
variable {K : Type} [Field K] [CharZero K]
variable {m n : ℕ} {u v : K⟦X⟧}

local instance : FaithfulSMul K[X] K⟦X⟧ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y h => by
    simpa [PowerSeries.algebraMap_apply'] using h

theorem alg_factor (s : K) (hm : 0 < m)
    (h : (m : K⟦X⟧)*(1-(X + C s))*derivative u = -(n : K⟦X⟧)*u) :
    IsAlgebraic K[X] u := by
  apply D02Euler.euler_eigen_algebraic (b := m) (a := n)
    (Int.ofNat_ne_zero.mpr hm.ne') (1-s)
  rw [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_sub,Polynomial.coe_X,
    Polynomial.coe_C,Polynomial.coe_C,Int.cast_natCast,Int.cast_natCast,map_natCast,map_natCast,map_sub,map_one]
  linear_combination -h

theorem P.equal (s : K) (hm : 0 < m) (h : P (X + C s) m m u v) :
    IsAlgebraic K[X] u := by
  let x := X + C s
  have dx : derivative x = 1 := by simp [x]
  have hx : IsAlgebraic K[X] x := by
    have hp (p : K[X]) : IsAlgebraic K[X] (p : K⟦X⟧) := by
      simpa [PowerSeries.algebraMap_apply'] using (isAlgebraic_algebraMap (A := K⟦X⟧) p)
    have h1 := hp (Polynomial.X + Polynomial.C s)
    rw [Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C] at h1
    exact h1
  have hn : IsAlgebraic K[X] (N x u v) := alg_factor s hm (h.norm_eq dx)
  have hs : IsAlgebraic K[X] (u-x*v) := alg_factor s hm (h.trace_eq dx)
  have h₁ : IsAlgebraic K[X] (1-x) := isAlgebraic_one.sub hx
  have hne : 1-x ≠ 0 := by
    intro hz
    have hd := congrArg derivative hz
    rw [map_sub,dx,map_zero] at hd
    simp at hd
  have hsquare : IsAlgebraic K[X] (((1-x)*u - (u-x*v))^2) := by
    rw [show ((1-x)*u - (u-x*v))^2 = x*((u-x*v)^2 - (1-x)*N x u v) by unfold N;ring]
    exact hx.mul ((hs.pow 2).sub (h₁.mul hn))
  have hu := (IsAlgebraic.of_pow (by decide : 0 < 2) hsquare).add hs
  rw [sub_add_cancel] at hu
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) h₁ hu

theorem P.algebraic (s : K) (hm : 0 < m) (h : P (X + C s) m 1 u v) :
    IsAlgebraic K[X] u := by
  have hx : derivative (X + C s) = 1 := by simp
  exact descend (alg_factor s hm (h.norm_eq hx)) hm (P.equal s hm (P.power hx h m))

end D02Half
#print axioms D02Half.alg_factor
#print axioms D02Half.P.equal
#print axioms D02Half.P.algebraic
