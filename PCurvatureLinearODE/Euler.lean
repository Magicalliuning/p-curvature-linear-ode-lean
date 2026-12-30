/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.GaussScalar
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace PCurvatureLinearODE
open Polynomial Matrix
open scoped PowerSeries

/-- One composition step `y ↦ b (X - c) y' - a y` on polynomial-coefficient linear ODEs. -/
noncomputable def eulerStep (b c a : ℤ) (coeffs : ℕ → Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C b * (Polynomial.X - Polynomial.C c) * Polynomial.derivative (coeffs 0) -
      Polynomial.C a * coeffs 0
  | i + 1 =>
      Polynomial.C b * (Polynomial.X - Polynomial.C c) *
        (Polynomial.derivative (coeffs (i + 1)) + coeffs i) -
      Polynomial.C a * coeffs (i + 1)

/-- Explicit polynomial coefficients of the iterated $r$-th order Fuchsian Euler operator
$\prod_{k=0}^{r-1} \bigl(b (X - c) \frac{d}{dX} - a_k\bigr)$ acting on $y \mapsto \sum_{i=0}^r c_i y^{(i)}$. -/
noncomputable def fuchsianEulerCoeff (b c : ℤ) :
    (r : ℕ) → (Fin r → ℤ) → ℕ → Polynomial ℤ
  | 0, _ => fun i => if i = 0 then 1 else 0
  | r + 1, a => eulerStep b c (a 0) (fuchsianEulerCoeff b c r (fun j => a j.succ))

def evalDiffOp {R : Type*} [CommRing R] (r : ℕ) (coeffs : ℕ → R[X]) (y : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (r + 1), coeffs i * Polynomial.derivative^[i] y

lemma fuchsianEulerCoeff_gt (b c : ℤ) :
    ∀ (r : ℕ) (a : Fin r → ℤ) (i : ℕ), r < i → fuchsianEulerCoeff b c r a i = 0
  | 0, _, i, hi => by simp [fuchsianEulerCoeff, Nat.ne_of_gt hi]
  | r + 1, a, i, hi => by
    cases i with
    | zero => omega
    | succ j =>
      have h1 : fuchsianEulerCoeff b c r (fun k => a k.succ) (j + 1) = 0 :=
        fuchsianEulerCoeff_gt b c r (fun k => a k.succ) (j + 1) (by omega)
      have h2 : fuchsianEulerCoeff b c r (fun k => a k.succ) j = 0 :=
        fuchsianEulerCoeff_gt b c r (fun k => a k.succ) j (by omega)
      simp [fuchsianEulerCoeff, eulerStep, h1, h2]

lemma fuchsianEulerCoeff_top (b c : ℤ) :
    ∀ (r : ℕ) (a : Fin r → ℤ),
      fuchsianEulerCoeff b c r a r = (Polynomial.C b * (Polynomial.X - Polynomial.C c)) ^ r
  | 0, _ => by simp [fuchsianEulerCoeff]
  | r + 1, a => by
    have hgt := fuchsianEulerCoeff_gt b c r (fun k => a k.succ) (r + 1) (Nat.lt_succ_self r)
    have htop := fuchsianEulerCoeff_top b c r (fun k => a k.succ)
    simp only [fuchsianEulerCoeff, eulerStep, hgt, htop, Polynomial.derivative_zero, zero_add,
      mul_zero, sub_zero, pow_succ']

lemma fuchsianEulerCoeff_top_ne_zero {b : ℤ} (hb : b ≠ 0) (c : ℤ) (r : ℕ) (a : Fin r → ℤ) :
    fuchsianEulerCoeff b c r a r ≠ 0 := by
  rw [fuchsianEulerCoeff_top]
  apply pow_ne_zero
  apply mul_ne_zero (Polynomial.C_ne_zero.mpr hb)
  exact Polynomial.X_sub_C_ne_zero _

/-- `eulerStep` applies `y ↦ b (X - c) y' - a y` to the output of the differential operator. -/
lemma evalDiffOp_eulerStep {R : Type*} [CommRing R] (f : ℤ →+* R) (b c a : ℤ)
    (r : ℕ) (coeffs : ℕ → ℤ[X]) (hgt : ∀ i, r < i → coeffs i = 0) (y : R[X]) :
    evalDiffOp (r + 1) (fun i => (eulerStep b c a coeffs i).map f) y =
      Polynomial.C (f b) * (Polynomial.X - Polynomial.C (f c)) *
        Polynomial.derivative (evalDiffOp r (fun i => (coeffs i).map f) y) -
      Polynomial.C (f a) * evalDiffOp r (fun i => (coeffs i).map f) y := by
  unfold evalDiffOp
  set L : R[X] := Polynomial.C (f b) * (Polynomial.X - Polynomial.C (f c))
  have hderiv : Polynomial.derivative (∑ i ∈ Finset.range (r + 1), (coeffs i).map f * Polynomial.derivative^[i] y) =
      ∑ i ∈ Finset.range (r + 1),
        ((Polynomial.derivative (coeffs i)).map f * Polynomial.derivative^[i] y +
         (coeffs i).map f * Polynomial.derivative^[i + 1] y) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_map, Function.iterate_succ_apply']
  rw [hderiv, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  -- Shift the second sum `∑ i ∈ range (r + 1), L * ((coeffs i).map f * y^{(i+1)})`
  -- and compare with `∑ j ∈ range (r + 2), (eulerStep b c a coeffs j).map f * y^{(j)}`.
  rw [Finset.sum_range_succ']
  have h0 : (eulerStep b c a coeffs 0).map f * Polynomial.derivative^[0] y =
      L * ((Polynomial.derivative (coeffs 0)).map f * Polynomial.derivative^[0] y) -
      Polynomial.C (f a) * ((coeffs 0).map f * Polynomial.derivative^[0] y) := by
    simp only [eulerStep, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, L]
    ring
  rw [h0]
  have hsucc : ∑ i ∈ Finset.range (r + 1),
        (eulerStep b c a coeffs (i + 1)).map f * Polynomial.derivative^[i + 1] y =
      (∑ i ∈ Finset.range (r + 1),
        L * ((Polynomial.derivative (coeffs (i + 1))).map f * Polynomial.derivative^[i + 1] y)) +
      (∑ i ∈ Finset.range (r + 1),
        L * ((coeffs i).map f * Polynomial.derivative^[i + 1] y)) -
      (∑ i ∈ Finset.range (r + 1),
        Polynomial.C (f a) * ((coeffs (i + 1)).map f * Polynomial.derivative^[i + 1] y)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eulerStep, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, L]
    ring
  rw [hsucc]
  -- Split off `i = 0` from the `derivative` and `C (f a)` sums, and drop `i = r + 1` where `coeffs (r + 1) = 0`.
  have hr1 : coeffs (r + 1) = 0 := hgt (r + 1) (Nat.lt_succ_self r)
  have hshift1 : (∑ i ∈ Finset.range (r + 1),
        L * ((Polynomial.derivative (coeffs (i + 1))).map f * Polynomial.derivative^[i + 1] y)) +
      L * ((Polynomial.derivative (coeffs 0)).map f * Polynomial.derivative^[0] y) =
      ∑ i ∈ Finset.range (r + 1),
        L * ((Polynomial.derivative (coeffs i)).map f * Polynomial.derivative^[i] y) := by
    have h := Finset.sum_range_succ'
      (fun i => L * ((Polynomial.derivative (coeffs i)).map f * Polynomial.derivative^[i] y)) (r + 1)
    rw [Finset.sum_range_succ] at h
    simp only [hr1, Polynomial.derivative_zero, Polynomial.map_zero, zero_mul, mul_zero, add_zero] at h
    exact h.symm
  have hshift2 : (∑ i ∈ Finset.range (r + 1),
        Polynomial.C (f a) * ((coeffs (i + 1)).map f * Polynomial.derivative^[i + 1] y)) +
      Polynomial.C (f a) * ((coeffs 0).map f * Polynomial.derivative^[0] y) =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C (f a) * ((coeffs i).map f * Polynomial.derivative^[i] y) := by
    have h := Finset.sum_range_succ'
      (fun i => Polynomial.C (f a) * ((coeffs i).map f * Polynomial.derivative^[i] y)) (r + 1)
    rw [Finset.sum_range_succ] at h
    simp only [hr1, Polynomial.map_zero, zero_mul, mul_zero, add_zero] at h
    exact h.symm
  linear_combination hshift1 - hshift2

/-- On `(X - c)^m`, the Fuchsian Euler operator acts as multiplication by `∏ k, (b * m - a k)`. -/
lemma evalDiffOp_fuchsianEuler_pow {R : Type*} [CommRing R] (f : ℤ →+* R) (b c : ℤ) (m : ℕ) :
    ∀ (r : ℕ) (a : Fin r → ℤ),
      evalDiffOp r (fun i => (fuchsianEulerCoeff b c r a i).map f)
        ((Polynomial.X - Polynomial.C (f c)) ^ m) =
      Polynomial.C (∏ k : Fin r, (f b * (m : R) - f (a k))) *
        (Polynomial.X - Polynomial.C (f c)) ^ m
  | 0, _ => by simp [evalDiffOp, fuchsianEulerCoeff]
  | r + 1, a => by
    rw [fuchsianEulerCoeff,
      evalDiffOp_eulerStep f b c (a 0) r _ (fuchsianEulerCoeff_gt b c r (fun k => a k.succ)),
      evalDiffOp_fuchsianEuler_pow f b c m r (fun k => a k.succ),
      Fin.prod_univ_succ]
    set P : R := ∏ k : Fin r, (f b * (m : R) - f (a k.succ))
    set Z : R[X] := Polynomial.X - Polynomial.C (f c)
    have hderivZ : Polynomial.derivative (Z ^ m) = (m : R[X]) * Z ^ (m - 1) := by
      rw [Polynomial.derivative_pow]
      have hZ1 : Polynomial.derivative Z = 1 := by simp [Z]
      rw [hZ1, mul_one, map_natCast]
    have hmulZ : Z * Polynomial.derivative (Z ^ m) = (m : R[X]) * Z ^ m := by
      rw [hderivZ]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    rw [Polynomial.derivative_C_mul]
    calc Polynomial.C (f b) * Z * (Polynomial.C P * Polynomial.derivative (Z ^ m)) -
          Polynomial.C (f (a 0)) * (Polynomial.C P * Z ^ m)
        = Polynomial.C (f b) * Polynomial.C P * (Z * Polynomial.derivative (Z ^ m)) -
          Polynomial.C (f (a 0)) * Polynomial.C P * Z ^ m := by ring
      _ = Polynomial.C (f b) * Polynomial.C P * ((m : R[X]) * Z ^ m) -
          Polynomial.C (f (a 0)) * Polynomial.C P * Z ^ m := by rw [hmulZ]
      _ = Polynomial.C ((f b * (m : R) - f (a 0)) * P) * Z ^ m := by
          simp only [map_mul, map_sub, map_natCast]
          ring

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.fuchsianEulerCoeff_top_ne_zero
#print axioms PCurvatureLinearODE.evalDiffOp_eulerStep
#print axioms PCurvatureLinearODE.evalDiffOp_fuchsianEuler_pow
