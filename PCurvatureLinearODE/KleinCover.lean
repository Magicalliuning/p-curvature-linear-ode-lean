/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Classical polynomial covers for hypergeometric equations. The differential
criterion is implemented using integral polynomial identities.
-/
module

public import PCurvatureLinearODE.KleinNormal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace D02Klein
open Polynomial

structure Cover where
  d : ℕ
  n : ℕ
  m : ℕ
  c : ℕ
  k : ℕ
  U : ℤ[X]
  V : ℤ[X]
  hd : 0 < d
  hn : 0 < n
  hm : 0 < m
  hc : 0 < c
  hk : 0 < k
  balance : 2*d*m + 2*d*n = d*m*n + 4*m
  diff : (U.eval 1)^n ≠ (U.eval 0)^n
  separate : ∀ {F : Type} [Field F] [CharZero F] (t : F), aeval t U = 0 → aeval t V ≠ 0
  jac : (m*U*derivative V - n*V*derivative U)^2 + k*V^m = c*U^n
  hess : (n : ℤ[X])^2 * (d*U*derivative (derivative U) -
    ((d : ℤ[X])-1)*(derivative U)^2)*V^2 = ((d : ℤ[X])-1)*k*V^m

namespace Cover

variable (A : Cover) {F R : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R]
variable [Algebra R F] [FaithfulSMul R F]

def eqn (z : R) : R[X] :=
  C ((A.c : R)*(1-z)) * (A.U.map (Int.castRingHom R))^A.n -
    A.k * (A.V.map (Int.castRingHom R))^A.m

theorem eval_eqn (z : R) (t : F) : aeval t (A.eqn z) =
    A.c*(1-algebraMap R F z)*(aeval t A.U)^A.n - A.k*(aeval t A.V)^A.m := by
  have h (p : ℤ[X]) : aeval t (p.map (Int.castRingHom R)) = aeval t p := by
    rw [aeval_def,eval₂_map,aeval_def]
    congr 1
    exact RingHom.ext fun a => by simp
  simp only [eqn,map_sub,map_mul,map_pow,map_natCast,aeval_C,map_one,h]

theorem root [IsAlgClosed F] (D : Derivation ℤ F F) (z : R)
    (hx : D (algebraMap R F z) = 1) :
    ∃ t : F, IsAlgebraic R t ∧
      A.c*(1-algebraMap R F z)*(aeval t A.U)^A.n = A.k*(aeval t A.V)^A.m := by
  let f := A.eqn z
  have ne : aeval (1 : F) f ≠ aeval (0 : F) f := by
    intro he
    have hc (p : ℤ[X]) (a : ℤ) : aeval (a : F) p = ((p.eval a : ℤ) : F) := by
      exact eval₂_hom (p := p) (Int.castRingHom F) a
    have ho (p : ℤ[X]) : aeval (1 : F) p = ((p.eval 1 : ℤ) : F) := by simpa using hc p 1
    have hz (p : ℤ[X]) : aeval (0 : F) p = ((p.eval 0 : ℤ) : F) := by simpa using hc p 0
    unfold f at he
    rw [eval_eqn,eval_eqn,ho,ho,hz,hz] at he
    have h := congrArg D he
    simp only [← Int.cast_pow,Derivation.map_intCast,Derivation.map_natCast,Derivation.leibniz,
      smul_eq_mul,map_sub,Derivation.map_one_eq_zero,hx,mul_zero,zero_add,add_zero,
      sub_zero,zero_sub,mul_neg,mul_one] at h
    have ha : (A.c : F) ≠ 0 := Nat.cast_ne_zero.mpr A.hc.ne'
    apply A.diff
    apply Int.cast_injective (α := F)
    apply mul_left_cancel₀ ha
    linear_combination -h
  have hd : (f.map (algebraMap R F)).degree ≠ 0 := by
    intro h
    have e := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
    apply ne
    rw [aeval_def,aeval_def,← eval_map,← eval_map,e,eval_C,eval_C]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hd
  have he : aeval t f = 0 := by rw [aeval_def,← eval_map];exact ht
  have hf : f ≠ 0 := fun e => ne (by rw [e,map_zero,map_zero])
  exact ⟨t,⟨f,hf,he⟩,sub_eq_zero.mp ((A.eval_eqn z t).symm.trans he)⟩

end Cover
end D02Klein
