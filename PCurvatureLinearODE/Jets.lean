/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Basic

/-!
Finite-jet divisibility. No embedding of the whole rational power series
ring into a ring of positive characteristic is used.
-/
open PowerSeries
namespace PCurvatureLinearODE.Jets

variable {p : ℕ} [Fact p.Prime] {N m : ℕ} {f g : ℚ⟦X⟧}

def Bounded (p N : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ k ≤ N, padicNorm p (coeff k f) ≤ 1

def Small (p N : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ k ≤ N, padicNorm p (coeff k f) < 1

lemma of_coprime (h : ∀ k ≤ N, Nat.Coprime (coeff k f).den p) : Bounded p N f := by
  intro k hk
  have hd := padicNorm.nat_eq_one_iff (p := p) (coeff k f).den |>.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp (h k hk).symm)
  have he := padicNorm.div (p := p) ((coeff k f).num : ℚ) ((coeff k f).den : ℚ)
  rw [Rat.num_div_den, hd, div_one] at he
  exact he.trans_le (padicNorm.of_int _)

lemma Bounded.mul (hf : Bounded p N f) (hg : Bounded p N g) : Bounded p N (f * g) := by
  intro k hk
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun a ha => ?_) zero_le_one
  have hs := Finset.mem_antidiagonal.mp ha
  rw [padicNorm.mul]
  exact (mul_le_mul_of_nonneg_right (hf a.1 (by omega)) (padicNorm.nonneg _)).trans
    (by rw [one_mul]; exact hg a.2 (by omega))

lemma Bounded.mul_small (hf : Bounded p N f) (hg : Small p N g) : Small p N (f * g) := by
  intro k hk
  rw [coeff_mul]
  refine padicNorm.sum_lt' (fun a ha => ?_) zero_lt_one
  have hs := Finset.mem_antidiagonal.mp ha
  rw [padicNorm.mul]
  exact (mul_le_mul_of_nonneg_right (hf a.1 (by omega)) (padicNorm.nonneg _)).trans_lt
    (by rw [one_mul]; exact hg a.2 (by omega))

lemma Bounded.derivative_p (hf : Bounded p (N + p) f) :
    Small p N (PowerSeries.derivative^[p] f) := by
  intro k hk
  rw [coeff_iterate_derivative, padicNorm.mul]
  have hd : p ∣ (k+1).ascFactorial p :=
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl).trans
      (Nat.factorial_dvd_ascFactorial (k+1) p)
  exact (mul_le_mul_of_nonneg_left (hf (k+p) (by omega)) (padicNorm.nonneg _)).trans_lt
    (by rw [mul_one]; exact (padicNorm.nat_lt_one_iff _).mpr hd)

/-- Division by a series with unit initial coefficient, accounting for its order.
Only the indicated windows of the three series are used. -/
theorem cancel (hprod : Small p (N + m) (f * g)) (hg : Bounded p (N + m) g)
    (hg0 : ∀ j < m, coeff j g = 0) (hgm : padicNorm p (coeff m g) = 1) :
    Small p N f := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have bound := hprod (k+m) (by omega)
    let s := Finset.antidiagonal (k+m)
    let F (a : ℕ × ℕ) := coeff a.1 f * coeff a.2 g
    have mem : (k,m) ∈ s := Finset.mem_antidiagonal.mpr rfl
    have rest : padicNorm p (∑ a ∈ s.erase (k,m), F a) < 1 := by
      refine padicNorm.sum_lt' (fun a ha => ?_) zero_lt_one
      obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
      have hs : a.1 + a.2 = k+m := Finset.mem_antidiagonal.mp ha
      by_cases h : a.2 < m
      · simp [F, hg0 _ h, padicNorm.zero]
      have ha1 : a.1 < k := by
        by_contra! hh
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      unfold F
      rw [padicNorm.mul]
      exact (mul_le_mul_of_nonneg_left (hg a.2 (by omega)) (padicNorm.nonneg _)).trans_lt
        (by rw [mul_one]; exact ih a.1 ha1 (by omega))
    rw [coeff_mul] at bound
    have ht : padicNorm p ((∑ a ∈ s, F a) - ∑ a ∈ s.erase (k,m), F a) < 1 :=
      padicNorm.sub.trans_lt (max_lt bound rest)
    rw [← Finset.add_sum_erase _ F mem, add_sub_cancel_right] at ht
    change padicNorm p (coeff k f * coeff m g) < 1 at ht
    rwa [padicNorm.mul, hgm, mul_one] at ht

end PCurvatureLinearODE.Jets

#print axioms PCurvatureLinearODE.Jets.of_coprime
#print axioms PCurvatureLinearODE.Jets.Bounded.derivative_p
#print axioms PCurvatureLinearODE.Jets.cancel
