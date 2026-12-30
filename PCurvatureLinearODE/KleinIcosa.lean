/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The classical icosahedral binary forms are used in affine coordinates.
-/
module

public import PCurvatureLinearODE.KleinCover
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace D02Klein
open Polynomial

def icoP : ℤ[X] := X^11 + C 11 * X^6 - X
def icoQ : ℤ[X] := C 228 * X^15 - X^20 - C 494 * X^10 - C 228 * X^5 - 1

set_option maxHeartbeats 1800000 in
def icosa : Cover where
  d := 12
  m := 3
  n := 5
  c := 43200
  k := 25
  U := icoP
  V := icoQ
  hd := by decide
  hm := by decide
  hn := by decide
  hc := by decide
  hk := by decide
  balance := by decide
  diff := by norm_num [icoP]
  separate := by
    intro F _ _ t hp hq
    simp only [icoP,icoQ,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_one,
      map_ofNat] at hp hq
    have h : t * (t^10+11*t^5-1) = 0 := by linear_combination hp
    rcases mul_eq_zero.mp h with h|h
    · rw [h] at hq
      norm_num at hq
    · have he : 3125*t^10 = 0 := by
        linear_combination (1-t^10+239*t^5)*h - hq
      have h0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
      have hz : t = 0 := by_contra fun ht => pow_ne_zero 10 ht h0
      rw [hz] at h
      norm_num at h
  jac := by
    simp only [icoP,icoQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_X,derivative_one,map_ofNat]
    norm_num
    <;> ring
  hess := by
    simp only [icoP,icoQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_X,derivative_one,derivative_zero]
    norm_num [derivative_mul,derivative_pow]
    <;> ring

end D02Klein
