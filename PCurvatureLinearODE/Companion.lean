/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
The companion matrix definition and companion_solves are adapted from
constantterm/gln, PCurvature/ReductionToIrreducible/SolutionsModuloPrime.lean
at 9924a353b78b2920c20fdf585ae0e302d6206451 (Apache 2.0).
-/
import PCurvatureLinearODE.Omega
import Mathlib.Data.Rat.Lemmas

/-!
Pass from one scalar power series and from a fundamental family to two
different modular statements, without any assumption of algebraicity.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial Matrix Filter
open scoped PowerSeries

def companion (r : ℕ) (a : ℕ → ℤ[X]) : Matrix (Fin r) (Fin r) ℤ[X] :=
  .of fun i j => if h : i + 1 < r then if j = ⟨i + 1, h⟩ then a r else 0 else -a j

theorem companion_solves {R : Type*} [CommRing R] {r : ℕ} {a : ℕ → ℤ[X]}
    (f : ℤ[X] →+* R) (D : R → R) {y : R}
    (h : ∑ i ∈ .range (r + 1), f (a i) * D^[i] y = 0) (i : Fin r) :
    f (a r) * D (D^[i] y) = ∑ j, f (companion r a i j) * D^[j] y := by
  rw [← Function.iterate_succ_apply' D]
  by_cases hi : i + 1 < r
  · simp [companion, hi, apply_ite f]
  · rw [Finset.sum_range_succ, Finset.sum_range] at h
    rw [show i.1.succ = r by omega]
    simpa [companion, hi] using eq_neg_of_add_eq_zero_right h

variable {ω : Nat.Primes → ℤ}

theorem shift (hω : omegaSuperlinear ω) (r : ℕ) :
    omegaSuperlinear (fun p => ω p - r) := by
  unfold omegaSuperlinear at *
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hω.eventually (eventually_ge_atTop (b + r))] with p hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
  have h : (b + (r : ℝ)) * (p : ℝ) ≤ ω p := (le_div_iff₀ hp0).mp hp
  rw [le_div_iff₀ hp0, Int.cast_sub, Int.cast_natCast]
  linarith [mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg (α := ℝ) r)]

theorem integral_jet {f : ℚ⟦X⟧} (hf : omegaIntegral ω (PowerSeries.coeff · f))
    {r i : ℕ} (hi : i ≤ r) :
    omegaIntegral (fun p => ω p - r)
      (PowerSeries.coeff · (PowerSeries.derivative^[i] f)) := by
  intro p k hk
  dsimp only at hk ⊢
  rw [PowerSeries.coeff_iterate_derivative]
  have h := hf p (k+i) (by omega)
  have h₁ : Nat.Coprime (((k+1).ascFactorial i : ℕ) : ℚ).den p := by simp
  exact (h₁.mul_left h).coprime_dvd_left (Rat.mul_den_dvd _ _)

theorem scalar_singular {r : ℕ} (hr : 0 < r) (a : ℕ → ℤ[X]) (f : ℚ⟦X⟧)
    (hf : f ≠ 0) (hsol : ∑ i ∈ Finset.range (r+1),
        expand (a i) * PowerSeries.derivative^[i] f = 0)
    (hω : omegaSuperlinear ω) (hint : omegaIntegral ω (PowerSeries.coeff · f)) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p →
      ∀ k, (p : ℤ) ∣ (higher (a r) (companion r a) p).det.coeff k := by
  let Y : Matrix (Fin r) Unit ℚ⟦X⟧ :=
    .of fun i _ => PowerSeries.derivative^[i.val] f
  exact singular_curvature_of_one_solution (a r) (companion r a) Y ⟨0,hr⟩ () hf
    (fun i _ => companion_solves (a := a) expand PowerSeries.derivative hsol i)
    (shift hω r) (fun i _ => integral_jet hint i.isLt.le)

theorem scalar_full_rank {r : ℕ} (a : ℕ → ℤ[X]) (f : Fin r → ℚ⟦X⟧)
    (hsol : ∀ j, ∑ i ∈ Finset.range (r+1),
        expand (a i) * PowerSeries.derivative^[i] (f j) = 0)
    (hw : (Matrix.of fun i j : Fin r => PowerSeries.derivative^[i.val] (f j)).det ≠ 0)
    (hω : omegaSuperlinear ω) (hint : ∀ j, omegaIntegral ω (PowerSeries.coeff · (f j))) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ZeroCurvature (a r) (companion r a) p := by
  exact zero_curvature_of_fundamental_matrix (a r) (companion r a)
    (Matrix.of fun i j : Fin r => PowerSeries.derivative^[i.val] (f j)) hw
    (fun i j => companion_solves (a := a) expand PowerSeries.derivative (hsol j) i)
    (shift hω r) (fun i j => integral_jet (hint j) i.isLt.le)

theorem order_one_curvature (a : ℕ → ℤ[X]) (f : ℚ⟦X⟧) (hf : f ≠ 0)
    (hsol : ∑ i ∈ Finset.range 2, expand (a i) * PowerSeries.derivative^[i] f = 0)
    (hω : omegaSuperlinear ω) (hint : omegaIntegral ω (PowerSeries.coeff · f)) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ZeroCurvature (a 1) (companion 1 a) p := by
  apply scalar_full_rank a (fun _ => f) (fun _ => hsol) _ hω (fun _ => hint)
  simpa [Matrix.det_fin_one] using hf

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.scalar_singular
#print axioms PCurvatureLinearODE.Transfer.scalar_full_rank
#print axioms PCurvatureLinearODE.Transfer.order_one_curvature
