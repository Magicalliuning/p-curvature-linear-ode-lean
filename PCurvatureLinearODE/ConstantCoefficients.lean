/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.RHS
import Mathlib.Tactic.FieldSimp

/-!
Single-solution polynomiality for all constant-coefficient homogeneous
linear equations. We allow the initial conditions to be arbitrary. We
only use a window of length p+r at arbitrarily large primes. The leading
coefficient may be any nonzero rational.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open PowerSeries
open scoped Polynomial

def PrimeWindows (r : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ L : ℕ, ∃ p > L, Nat.Prime p ∧ ∀ k ≤ p+r, Nat.Coprime (coeff k f).den p

theorem windows_of_omega {ω : Nat.Primes → ℤ} {f : ℚ⟦X⟧}
    (hω : omegaSuperlinear ω) (hf : omegaIntegral ω (coeff · f)) (r : ℕ) :
    PrimeWindows r f := by
  intro L
  obtain ⟨p₀,hp₀⟩ := eventually_ge_linear hω 1 r
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (p₀+L+1)
  refine ⟨p,by omega,hpr,fun k hk => hf ⟨p,hpr⟩ k ?_⟩
  refine le_trans ?_ (hp₀ ⟨p,hpr⟩ (by change p₀ ≤ p; omega))
  exact Int.ofNat_le.mpr (by change k ≤ 1*p+r; omega)

lemma PrimeWindows.deriv {r : ℕ} {f : ℚ⟦X⟧} (hf : PrimeWindows (r+1) f) :
    PrimeWindows r (derivative f) := by
  intro L
  obtain ⟨p,hp,hpr,h⟩ := hf L
  refine ⟨p,hp,hpr,fun k hk => ?_⟩
  rw [coeff_derivative]
  have h₁ : Nat.Coprime ((k : ℚ)+1).den p := by
    rw [← Nat.cast_succ]; simp
  exact ((h (k+1) (by omega)).mul_left h₁).coprime_dvd_left (Rat.mul_den_dvd _ _)

theorem constant_coeff_vanish (r : ℕ) (a : ℕ → ℚ) (f : ℚ⟦X⟧) (ha : a r ≠ 0)
    (he : ∑ i ∈ Finset.range (r+1), C (a i) * derivative^[i] f = 0)
    (hf : PrimeWindows r f) : derivative^[r] f = 0 := by
  induction r generalizing a f with
  | zero =>
    have h : C (a 0) * f = 0 := by simpa using he
    exact (mul_eq_zero.mp h).resolve_left (by simpa using ha)
  | succ r ih =>
    rw [Finset.sum_range_succ'] at he
    by_cases h₀ : a 0 = 0
    · have h : ∑ i ∈ Finset.range (r+1),
          C (a (i+1)) * derivative^[i] (derivative f) = 0 := by
        simpa only [h₀, map_zero, zero_mul, add_zero, Function.iterate_succ_apply] using he
      exact ih (fun i => a (i+1)) (derivative f) ha h hf.deriv
    · let b (i : Fin (r+1)) := Polynomial.C (a (i.val+1))
      have e : C (-(a 0)) * f =
          ∑ i : Fin (r+1), (b i : ℚ⟦X⟧) * derivative^[i.val+1] f := by
        rw [Finset.sum_range] at he
        simpa [b] using (eq_neg_of_add_eq_zero_left he).symm
      have h := polynomial_of_lowering (m := 0) (K := 0) f (-a 0) (neg_ne_zero.mpr h₀)
        b (by intro i; simp [b]) (by
          intro n _
          simpa only [Function.iterate_zero_apply, coeff_C_mul, map_sum] using congrArg (coeff n) e) hf
      have hzero : f = 0 := by simpa using h
      rw [hzero]
      exact Function.iterate_fixed (map_zero (derivative (R := ℚ))) _

theorem trunc_of_derivative_zero {r : ℕ} {f : ℚ⟦X⟧} (h : derivative^[r] f = 0) :
    f = (trunc r f : ℚ[X]) := by
  ext k
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ k by omega)
    have he := congrArg (coeff j) h
    rw [coeff_iterate_derivative, map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos j r).ne')

theorem trunc_conclusions {r : ℕ} {f : ℚ⟦X⟧} (h : f = (trunc r f : ℚ[X])) :
    IsAlgebraic ℚ[X] f ∧ ∃ N : ℕ, N ≠ 0 ∧ IsCoeffIntegralAdjointInvNat f N := by
  constructor
  · have ht : f = algebraMap ℚ[X] ℚ⟦X⟧ (trunc r f) := by
      simpa [PowerSeries.algebraMap_apply'] using h
    rw [ht]
    exact isAlgebraic_algebraMap _
  · let N := ∏ i ∈ Finset.range r, (coeff i f).den
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (coeff i f).den_nz
    refine ⟨N,hN,fun k => ?_⟩
    by_cases hk : k < r
    · let x := coeff k f
      have hd : x.den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
      obtain ⟨l,hl⟩ := hd
      have h₁ : (1/(N : ℚ)) ∈ ℤAdjoinInvNat N :=
        Algebra.subset_adjoin (Set.mem_singleton _)
      have h₂ : ((x.num : ℚ) * (l : ℚ)) ∈ ℤAdjoinInvNat N :=
        mul_mem (intCast_mem _ _) (natCast_mem _ _)
      have he : x = (x.num : ℚ) * l * (1 / N : ℚ) := by
        have ht : (N : ℚ) = (x.den : ℚ) * l := by exact_mod_cast hl
        have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        have hmul : x * (x.den : ℚ) = x.num :=
          (eq_div_iff (Nat.cast_ne_zero.mpr x.den_nz)).mp (Rat.num_div_den x).symm
        rw [← mul_div_assoc, mul_one, eq_div_iff hn, ht, ← mul_assoc, hmul]
      change x ∈ ℤAdjoinInvNat N
      rw [he]
      exact mul_mem h₂ h₁
    · have hz := congrArg (coeff k) h
      rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_right hk] at hz
      rw [hz]
      exact zero_mem _

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.constant_coeff_vanish
#print axioms PCurvatureLinearODE.Transfer.trunc_of_derivative_zero
#print axioms PCurvatureLinearODE.Transfer.trunc_conclusions
