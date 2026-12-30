/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The classical octahedral binary forms are used in affine coordinates.
-/
module

public import PCurvatureLinearODE.KleinCover
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace D02Klein
open Polynomial

def octP : ℤ[X] := X^8 + C 14 * X^4 + 1
def octQ : ℤ[X] := X^5 - X

def octa : Cover where
  d := 8
  m := 4
  n := 3
  c := 16
  k := 1728
  U := octP
  V := octQ
  hd := by decide
  hm := by decide
  hn := by decide
  hc := by decide
  hk := by decide
  balance := by decide
  diff := by norm_num [octP]
  separate := by
    intro F _ _ t hp hq
    simp only [octP,octQ,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_one,
      map_ofNat] at hp hq
    have h : t * (t^4-1) = 0 := by linear_combination hq
    rcases mul_eq_zero.mp h with h|h
    · rw [h] at hp
      norm_num at hp
    · have he : (16 : F) = 0 := by linear_combination hp - (t^4+15)*h
      norm_num at he
  jac := by
    simp only [octP,octQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_X,derivative_one,map_ofNat]
    norm_num
    <;> ring
  hess := by
    simp only [octP,octQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_X,derivative_one,derivative_zero]
    norm_num [derivative_mul,derivative_pow]
    <;> ring

end D02Klein
