/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Precision
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Algebraic.Basic

/-!
A single-solution case of linear Lam–Litt independent of the p-curvature
theorem. On setting g = D^m f, the operator on the right of
c g = sum bᵢ D^(i+1) g strictly lowers polynomial degree. Reduction
through order p-1 therefore forces g to vanish in that window modulo p.
The proof also allows polynomial forcing supported below a fixed cutoff.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open PowerSeries
open scoped Polynomial

private theorem nonexpansive {p : ℕ} [Fact p.Prime] (x : ℚ)
    (h : Nat.Coprime x.den p) : padicNorm p x ≤ 1 := by
  have hd := (padicNorm.nat_eq_one_iff (p := p) x.den).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp h.symm)
  have he := padicNorm.div (p := p) (x.num : ℚ) (x.den : ℚ)
  rw [Rat.num_div_den, hd, div_one] at he
  exact he.trans_le (padicNorm.of_int _)

private theorem window {p r K : ℕ} [Fact p.Prime] (g : ℚ⟦X⟧) (c : ℚ)
    (b : Fin r → ℚ[X]) (hb : ∀ i, (b i).natDegree ≤ i.val)
    (hc : padicNorm p c = 1)
    (ht : ∀ (i : Fin r) (j : ℕ), j ≤ i.val → padicNorm p ((b i).coeff j) ≤ 1)
    (hint : ∀ j ≤ p+r, padicNorm p (coeff j g) ≤ 1)
    (he : ∀ n ≥ K, c * coeff n g =
      ∑ i : Fin r, coeff n ((b i : ℚ⟦X⟧) * derivative^[i.val+1] g)) :
    ∀ n, K ≤ n → n < p → padicNorm p (coeff n g) < 1 := by
  have aux (d : ℕ) : ∀ n, p - n = d → K ≤ n → n < p → padicNorm p (coeff n g) < 1 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hd hn hnp
      suffices hh : padicNorm p (c * coeff n g) < 1 by
        rwa [padicNorm.mul, hc, one_mul] at hh
      rw [he n hn]
      refine padicNorm.sum_lt' (fun i _ => ?_) zero_lt_one
      rw [coeff_mul]
      refine padicNorm.sum_lt' (fun a ha => ?_) zero_lt_one
      have hs : a.1 + a.2 = n := Finset.mem_antidiagonal.mp ha
      rw [Polynomial.coeff_coe]
      by_cases hj : a.1 ≤ i.val
      · have hi := i.isLt
        rw [padicNorm.mul]
        refine (mul_le_mul_of_nonneg_right (ht i a.1 hj) (padicNorm.nonneg _)).trans_lt ?_
        rw [one_mul, coeff_iterate_derivative, padicNorm.mul]
        by_cases low : a.2 + (i.val+1) < p
        · refine (mul_le_mul_of_nonneg_right (padicNorm.of_nat _) (padicNorm.nonneg _)).trans_lt ?_
          rw [one_mul]
          exact ih (p - (a.2 + (i.val + 1))) (by omega) _ rfl (by omega) low
        · have hdiv : p ∣ (a.2+1).ascFactorial (i.val+1) := by
            apply (Fact.out : p.Prime).dvd_ascFactorial_iff.mpr
            refine ⟨p - (a.2+1), by omega, ?_⟩
            simpa only [Nat.add_sub_of_le (by omega : a.2+1 ≤ p)] using (dvd_rfl : p ∣ p)
          refine (mul_le_mul_of_nonneg_left (hint _ (by omega)) (padicNorm.nonneg _)).trans_lt ?_
          rw [mul_one]
          exact (padicNorm.nat_lt_one_iff _).mpr hdiv
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hb i) (by omega : i.val < a.1)),
          zero_mul, padicNorm.zero]
        exact zero_lt_one
  exact fun n => aux (p-n) n rfl

/-- A finite source term can be retained. The output gives the actual
polynomial, with at most m+K coefficients. -/
theorem polynomial_of_lowering {r m K : ℕ} (f : ℚ⟦X⟧) (c : ℚ) (hc : c ≠ 0)
    (b : Fin r → ℚ[X]) (hb : ∀ i, (b i).natDegree ≤ i.val)
    (he : ∀ n ≥ K, c * coeff n (derivative^[m] f) =
      ∑ i : Fin r, coeff n ((b i : ℚ⟦X⟧) * derivative^[i.val+1] (derivative^[m] f)))
    (hwin : ∀ L : ℕ, ∃ p > L, Nat.Prime p ∧
      ∀ k ≤ p+r+m, Nat.Coprime (coeff k f).den p) :
    f = (trunc (K+m) f : ℚ[X]) := by
  let g := derivative^[m] f
  let bound := Finset.univ.sup (fun i : Fin r =>
    (Finset.range (i.val+1)).sup fun t => ((b i).coeff t).den)
  have vanish (n : ℕ) (hn : K ≤ n) : coeff n g = 0 := by
    by_contra h
    let x := coeff n g
    obtain ⟨p, hp, hpr, hpint⟩ := hwin (bound + n + x.num.natAbs + x.den + c.num.natAbs + c.den)
    let : Fact p.Prime := ⟨hpr⟩
    have ht (i : Fin r) (j : ℕ) (hj : j ≤ i.val) : padicNorm p ((b i).coeff j) ≤ 1 := by
      have hle : ((b i).coeff j).den ≤ bound :=
        (Finset.le_sup (f := fun t => ((b i).coeff t).den)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (Finset.le_sup (f := fun l : Fin r => (Finset.range (l.val+1)).sup
          fun t => ((b l).coeff t).den) (Finset.mem_univ i))
      exact nonexpansive _ (hpr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) (by omega))).symm
    have hint (k : ℕ) (hk : k ≤ p+r) : padicNorm p (coeff k g) ≤ 1 := by
      unfold g
      rw [coeff_iterate_derivative, padicNorm.mul]
      exact (mul_le_mul_of_nonneg_right (padicNorm.of_nat _) (padicNorm.nonneg _)).trans
        (by rw [one_mul]; exact nonexpansive _ (hpint _ (by omega)))
    have hsmall := window g c b hb (unit_large (p := p) hc (by omega) (by omega)) ht hint he n hn (by omega)
    have hx : x ≠ 0 := h
    have hu : padicNorm p x = 1 := unit_large (x := x) hx (by omega) (by omega)
    exact (ne_of_lt hsmall) hu
  ext k
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have h := vanish j (by omega)
    unfold g at h
    rw [coeff_iterate_derivative, add_comm j m] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos j m).ne')

theorem algebraic_of_lowering {r m : ℕ} (f : ℚ⟦X⟧) (c : ℚ) (hc : c ≠ 0)
    (b : Fin r → ℚ[X]) (hb : ∀ i, (b i).natDegree ≤ i.val)
    (he : PowerSeries.C c * derivative^[m] f =
      ∑ i : Fin r, (b i : ℚ⟦X⟧) * derivative^[i.val+1] (derivative^[m] f))
    {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (coeff · f)) : IsAlgebraic ℚ[X] f := by
  have hw (L : ℕ) : ∃ p > L, Nat.Prime p ∧ ∀ k ≤ p+r+m, Nat.Coprime (coeff k f).den p := by
    obtain ⟨p₀,hp₀⟩ := eventually_ge_linear hω 1 (r+m)
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (p₀ + L + 1)
    refine ⟨p, by omega, hpr, fun k hk => hint ⟨p,hpr⟩ k ?_⟩
    refine le_trans ?_ (hp₀ ⟨p,hpr⟩ (by change p₀ ≤ p; omega))
    apply Int.ofNat_le.mpr
    change k ≤ 1*p+(r+m)
    omega
  have hp := polynomial_of_lowering (m := m) (K := 0) f c hc b hb (by
    intro n _
    simpa only [coeff_C_mul, map_sum] using congrArg (coeff n) he) hw
  have ht : f = algebraMap ℚ[X] ℚ⟦X⟧ (trunc (0+m) f) := by
    simpa [PowerSeries.algebraMap_apply'] using hp
  rw [ht]
  exact isAlgebraic_algebraMap _

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.polynomial_of_lowering
#print axioms PCurvatureLinearODE.Transfer.algebraic_of_lowering
