/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.KleinCover
import Mathlib.Tactic.NormNum

@[expose] public section

/-! A rational choice of tetrahedral forms with the two order-three
orbits represented by t⁴ ± 6t² − 3. -/
noncomputable section
namespace D02Klein
open Polynomial

def tetP : ℤ[X] := X^4 + C 6 * X^2 - C 3
def tetQ : ℤ[X] := X^4 - C 6 * X^2 - C 3

def tetra : Cover where
  d := 4
  m := 3
  n := 3
  c := 144
  k := 144
  U := tetP
  V := tetQ
  hd := by decide
  hm := by decide
  hn := by decide
  hc := by decide
  hk := by decide
  balance := by decide
  diff := by norm_num [tetP]
  separate := by
    intro F _ _ t hp hq
    simp only [tetP,tetQ,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_ofNat] at hp hq
    have h : 12*t^2 = 0 := by linear_combination hp - hq
    have h' := (mul_eq_zero.mp h).resolve_left (by norm_num)
    have ht : t = 0 := by_contra fun e => pow_ne_zero 2 e h'
    rw [ht] at hp
    norm_num at hp
  jac := by
    simp only [tetP,tetQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_C,map_ofNat]
    norm_num
    <;> ring
  hess := by
    simp only [tetP,tetQ,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,derivative_C,derivative_zero]
    norm_num [derivative_mul,derivative_pow]
    <;> ring

end D02Klein
