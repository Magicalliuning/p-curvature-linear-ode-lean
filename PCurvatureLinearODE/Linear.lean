/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.

Definitions and the bounded-denominator implication adapted from
Copyright 2026 The Formal Conjectures Authors.
FormalConjectures/LittProblems/1.lean, Apache-2.0, commit
afa871bc41c37d66121cea679f4e2c3553ac5e7a. Local names and Lean 4.34.1 syntax.
-/
import PCurvatureLinearODE.Rational
import PCurvatureLinearODE.System
import PCurvatureLinearODE.Lowering
import Mathlib.Data.Nat.PrimeFin

/-! Linear statements with rational polynomial coefficients.  SystemCriterion
is an argument of the algebraicity results except in the degree-lowering case. -/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial Filter
open scoped PowerSeries

def ℤAdjoinInvNat (N : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(1 / N : ℚ)}

/--
There exists $N$ such that for all $n$, the $n$-th coefficient of $f$ is in $\mathbb{Z}[1/N]$.

-/
def IsCoeffIntegralAdjointInvNat (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n f ∈ ℤAdjoinInvNat N

def IsSolutionOfLinearODE (r : ℕ) (a : ℕ → Polynomial ℚ) (f : PowerSeries ℚ) : Prop :=
  a r ≠ 0 ∧
    ∑ i ∈ Finset.range (r + 1), (a i : PowerSeries ℚ) * PowerSeries.derivative^[i] f = 0

lemma den_coprime_of_mem_adjoinInvNat {N p : ℕ} (hp : p.Prime)
    (hpN : p ∉ N.primeFactors) {q : ℚ} (hq : q ∈ ℤAdjoinInvNat N) :
    Nat.Coprime q.den p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [one_div, Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hN)]
      exact (hp.coprime_iff_not_dvd.mpr fun h => hpN <| Nat.mem_primeFactors.mpr ⟨hp, h, hN⟩).symm
  | algebraMap _ => simp
  | add _ _ _ _ ihx ihy => exact (ihx.mul_left ihy).coprime_dvd_left (Rat.add_den_dvd _ _)
  | mul _ _ _ _ ihx ihy => exact (ihx.mul_left ihy).coprime_dvd_left (Rat.mul_den_dvd _ _)

/-- Bounded denominators (`ℤ[1/N]`) imply superlinear `ω`-integrality. -/
lemma integrality_implies_omega_integrality
    (f : PowerSeries ℚ) (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    ∃ ω : Nat.Primes → ℤ, omegaSuperlinear ω ∧
      omegaIntegral ω (PowerSeries.coeff · f) := by
  refine ⟨fun p => if (p : ℕ) ∈ N.primeFactors then (-1 : ℤ) else (p : ℤ) ^ 2, ?_, ?_⟩
  · refine ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Filter.tendsto_comap).congr' ?_
    filter_upwards [(Filter.eventually_gt_atTop N).comap ((↑) : Nat.Primes → ℕ)] with p hpN_lt
    have hpN : (p : ℕ) ∉ N.primeFactors := fun hmem =>
      Nat.not_lt.mpr (Nat.le_of_mem_primeFactors hmem) hpN_lt
    simp [hpN, sq, p.2.ne_zero]
  · intro p j hj
    by_cases hpmem : (p : ℕ) ∈ N.primeFactors
    · simp only [hpmem, ite_true] at hj; omega
    · exact den_coprime_of_mem_adjoinInvNat p.2 hpmem (hN j)

/-- A single solution, with coefficients in one localization of the integers. -/
theorem lowering_integral {r m : ℕ} (f : ℚ⟦X⟧) (c : ℚ) (hc : c ≠ 0)
    (b : Fin r → ℚ[X]) (hb : ∀ i, (b i).natDegree ≤ i.val)
    (he : PowerSeries.C c * PowerSeries.derivative^[m] f =
      ∑ i : Fin r, (b i : ℚ⟦X⟧) * PowerSeries.derivative^[i.val+1] (PowerSeries.derivative^[m] f))
    (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) : IsAlgebraic ℚ[X] f := by
  obtain ⟨ω,hω,hint⟩ := integrality_implies_omega_integrality f N hN
  exact algebraic_of_lowering f c hc b hb he hω hint

theorem linear_lam_litt_full_rank_scalar_omega
    (hGK : SystemCriterion) {r : ℕ}
    (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (f : Fin r → PowerSeries ℚ)
    (hsol : ∀ j : Fin r, IsSolutionOfLinearODE r a (f j))
    (hwronsk : (Matrix.of fun i j : Fin r => PowerSeries.derivative^[i.val] (f j)).det ≠ 0)
    (ω : Nat.Primes → ℤ) (hω_sup : omegaSuperlinear ω)
    (hω_int : ∀ j : Fin r, omegaIntegral ω (PowerSeries.coeff · (f j))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L⟦X⟧) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  obtain ⟨d,hd,b,hc⟩ := clear_operator r a
  have flat := scalar_full_rank b f (fun j => clear_at_zero hc (f j) (hsol j).2)
    hwronsk hω_sup hω_int
  exact fun L _ _ s y hy => integer_scalar hGK b (clear_ne hd ha hc) flat L s y (clear_at hc L s y hy)

theorem linear_lam_litt_order_one_omega
    (hGK : SystemCriterion)
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω ∧ omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := by
  by_cases hf : f = 0
  · rw [hf]; exact isAlgebraic_zero
  · have hwronsk : (Matrix.of fun i j : Fin 1 => PowerSeries.derivative^[i.val] ((fun _ => f) j)).det ≠ 0 := by
      simpa [Matrix.det_fin_one] using hf
    have h := linear_lam_litt_full_rank_scalar_omega hGK a hODE.1 (fun _ => f)
      (fun _ => hODE) hwronsk ω hω.1 (fun _ => hω.2) ℚ 0 f
    refine h ?_
    simpa [Polynomial.taylor_zero] using hODE.2

theorem linear_lam_litt_order_one_integrality
    (hGK : SystemCriterion)
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : IsSolutionOfLinearODE 1 a f)
    (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := by
  obtain ⟨ω, hω_sup, hω_int⟩ := integrality_implies_omega_integrality f N hN
  exact linear_lam_litt_order_one_omega hGK a f hODE ω ⟨hω_sup, hω_int⟩

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.lowering_integral
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_full_rank_scalar_omega
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_order_one_omega
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_order_one_integrality
