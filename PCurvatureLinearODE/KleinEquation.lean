/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.KleinCoordinate
public import PCurvatureLinearODE.KleinPullback

@[expose] public section

namespace D02Klein
open Polynomial

variable {F R : Type} [Field F] [CharZero F] [IsAlgClosed F] [CommRing R] [IsDomain R]
variable [Algebra R F] [FaithfulSMul R F]

theorem Cover.algebraic (A : Cover) (D : Derivation ℤ F F)
    (hc : ∀ z, D z = 0 → IsAlgebraic R z)
    (z : R) (x y : F) (hz : x = algebraMap R F z) (hx : D x = 1)
    (he : 2*((A.d : F)*A.n)^2*x*(1-x)*D (D y) +
      (A.d : F)*A.n*((A.d : F)*A.n - 2*((A.d : F)-2+(A.d : F)*A.n)*x)*D y +
      2*((A.d : F)-1)*y = 0) :
    IsAlgebraic R y := by
  obtain ⟨t,hat,h⟩ := A.root D z (hz ▸ hx)
  rw [← hz] at h
  let p := aeval t A.U
  let q := aeval t A.V
  obtain ⟨hp,hq,L,hl,hj,hs⟩ := A.coordinate D hx h
  have hl0 := left_ne_zero_of_mul (hl.trans_ne one_ne_zero)
  let δ := L • D
  have hδ (f : F) : δ f = L*D f := rfl
  have ht : δ t = 1 := hl
  have hx' : δ x = L := by rw [hδ,hx,mul_one]
  have hv (g : ℤ[X]) : δ (aeval t g) = aeval t (derivative g) := by
    rw [Derivation.map_aeval,smul_eq_mul,ht,mul_one]
  have hbal : (A.d : F)*(2*(A.m : F)-((A.m : F)-2)*A.n) = 4*A.m := by
    have b := congrArg (fun a : ℕ => (a : F)) A.balance
    push_cast at b
    linear_combination b
  have hx0 : x ≠ 0 := by intro e; rw [e,map_zero] at hx; exact zero_ne_one hx
  have hx1 : 1-x ≠ 0 := by
    intro e
    have ha := congrArg D e
    simp [hx] at ha
  have hpalg (g : ℤ[X]) : IsAlgebraic R (aeval t g) := by
    induction g using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add];exact hf.add hg
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      exact (hc _ (D.map_algebraMap a)).mul (hat.pow i)
  refine normal_algebraic δ (fun w hw => hc _ ((mul_eq_zero.mp (hδ w ▸ hw)).resolve_left hl0))
    A.hd ht hat hp (hpalg A.U) ?_
  apply pullback δ hx' hx0 hx1 hp hq hl0 A.hm A.hn hj _ hbal _ (hδ y) (hδ (D y)) he
  · rw [hv,hv]
    exact hs
  · rw [hv,hv]
    simpa only [map_mul,map_sub,map_pow,map_one,map_natCast] using congrArg (aeval t) A.hess

end D02Klein
