/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.

The two integrality predicates are restated from The Formal Conjectures Authors,
FormalConjectures/LittProblems/1.lean (Apache-2.0). Local namespace only.
-/
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace PCurvatureLinearODE.Transfer
open Filter
open scoped PowerSeries

def omegaIntegral (ω : Nat.Primes → ℤ) (a : ℕ → ℚ) : Prop :=
  ∀ p : Nat.Primes, ∀ j : ℕ, (j : ℤ) ≤ ω p → Nat.Coprime (a j).den p

def omegaSuperlinear (ω : Nat.Primes → ℤ) : Prop :=
  Filter.Tendsto (fun p : Nat.Primes ↦ (ω p : ℝ) / p)
    (Filter.comap (fun p : Nat.Primes ↦ (p : ℕ)) Filter.atTop) Filter.atTop

lemma eventually_ge_linear {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω) (C B : ℕ) :
    ∃ p₀ : ℕ, ∀ p : Nat.Primes, p₀ ≤ (p : ℕ) → ((C * (p : ℕ) + B : ℕ) : ℤ) ≤ ω p := by
  have h := hω.eventually (Filter.eventually_ge_atTop ((C + B : ℕ) : ℝ))
  rw [Filter.eventually_comap] at h
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨p₀, fun p hp => ?_⟩
  have h1 : ((C + B : ℕ) : ℝ) ≤ (ω p : ℝ) / (p : ℝ) := hp₀ p hp p rfl
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  have h2 := (le_div_iff₀ hp_pos).mp h1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
  have h3 : ((C * (p : ℕ) + B : ℕ) : ℝ) ≤ (ω p : ℝ) := by
    push_cast at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg (α := ℝ) B)]
  exact_mod_cast h3

lemma unit_large {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0)
    (hn : x.num.natAbs < p) (hd : x.den < p) : padicNorm p x = 1 := by
  have hn' : ¬ (p : ℤ) ∣ x.num := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) hn
  have hd' : ¬ p ∣ x.den := Nat.not_dvd_of_pos_of_lt x.den_pos hd
  have h := padicNorm.div (p := p) (x.num : ℚ) (x.den : ℚ)
  rwa [Rat.num_div_den, (padicNorm.int_eq_one_iff _).mpr hn',
    (padicNorm.nat_eq_one_iff _).mpr hd', div_one] at h

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.eventually_ge_linear
#print axioms PCurvatureLinearODE.Transfer.unit_large
