/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff

/-!
Two-term recurrences for polynomial solutions.  An interval may be as short
as a single coefficient.  No characteristic restriction is needed before
the Wronskian test.  The indexing is P(n) c(n+1) = Q(n) c(n).
-/
noncomputable section
open Polynomial
namespace PCurvatureLinearODE

variable {K : Type*} [Field K]

private def seq (P Q : ℕ → K) (l : ℕ) : ℕ → K
  | 0 => if l = 0 then 1 else 0
  | n+1 => if n+1 = l then 1 else Q n * seq P Q l n / P n

private lemma seq_lt (P Q : ℕ → K) (l : ℕ) :
    ∀ n < l, seq P Q l n = 0 := by
  intro n
  induction n with
  | zero => intro h; simp [seq, Nat.ne_of_gt h]
  | succ n ih =>
    intro h
    rw [seq, if_neg (ne_of_lt h), ih (by omega), mul_zero, zero_div]

/-- A zero of P just before the interval permits a fresh start, and a zero
of Q at the right endpoint terminates the solution. -/
theorem polynomial_block (P Q : ℕ → K) (l r : ℕ) (hlr : l ≤ r)
    (start : ∀ n, n+1 = l → P n = 0)
    (inside : ∀ n, l ≤ n → n < r → P n ≠ 0) (stop : Q r = 0) :
    ∃ y : K[X], y.coeff l = 1 ∧ (∀ n < l, y.coeff n = 0) ∧
      (∀ n > r, y.coeff n = 0) ∧
      ∀ n, P n * y.coeff (n+1) = Q n * y.coeff n := by
  let y : K[X] := ∑ j ∈ Finset.range (r+1), C (seq P Q l j) * X^j
  have hc (n : ℕ) : y.coeff n = if n ≤ r then seq P Q l n else 0 := by
    simp [y, finset_sum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_iff, eq_comm]
  have lo (n : ℕ) (h : n < l) : y.coeff n = 0 := by
    rw [hc, if_pos (by omega), seq_lt P Q l n h]
  have hi (n : ℕ) (h : n > r) : y.coeff n = 0 := by
    rw [hc, if_neg (by omega)]
  refine ⟨y, ?_, lo, hi, ?_⟩
  · rw [hc, if_pos hlr]
    cases l <;> simp [seq]
  · intro n
    by_cases h : n < l
    · rw [lo n h, mul_zero]
      by_cases e : n+1 = l
      · rw [start n e, zero_mul]
      · rw [lo _ (by omega), mul_zero]
    rcases lt_trichotomy n r with hn | rfl | hn
    · rw [hc, hc, if_pos (by omega), if_pos (by omega), seq, if_neg (by omega)]
      exact mul_div_cancel₀ _ (inside n (by omega) hn)
    · rw [hi _ (by omega), stop, zero_mul, mul_zero]
    · rw [hi _ (by omega), hi _ (by omega), mul_zero, mul_zero]

/-- Two normalized blocks starting at 0 and w+1 are independent even
over the constants of the derivation, provided w+1 is nonzero in K. -/
theorem wronskian_of_blocks (f g : K[X]) (w : ℕ) (hw : ((w+1 : ℕ) : K) ≠ 0)
    (hf : f.coeff 0 = 1) (hg : g.coeff (w+1) = 1) (hl : ∀ n < w+1, g.coeff n = 0) :
    f * derivative g - derivative f * g ≠ 0 := by
  have h₁ : (f * derivative g).coeff w = ((w+1 : ℕ) : K) := by
    rw [coeff_mul, Finset.sum_eq_single (0,w)]
    · simp [coeff_derivative, hf, hg]
    · intro x hx hne
      have hs := Finset.mem_antidiagonal.mp hx
      have hxw : x.2 < w := by
        by_contra! h
        apply hne
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [coeff_derivative, hl (x.2+1) (by omega)]
      simp
    · exact fun h => (h (Finset.mem_antidiagonal.mpr (zero_add w))).elim
  have h₂ : (derivative f * g).coeff w = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hs := Finset.mem_antidiagonal.mp hx
    rw [hl x.2 (by omega), mul_zero]
  intro h
  have he := congrArg (fun z : K[X] => z.coeff w) h
  rw [coeff_sub, h₁, h₂, sub_zero, coeff_zero] at he
  exact hw he
/-- If a two-term recurrence has two disjoint admissible blocks separated
at a zero w of P, then two polynomial solutions have nonzero Wronskian.
Only the two endpoint zeros of Q are required. -/
theorem two_blocks (P Q : ℕ → K) (u w v : ℕ) (hu : u < w) (hv : w < v)
    (hw : ((w+1 : ℕ) : K) ≠ 0)
    (hP : P w = 0) (hQ : Q u = 0) (hR : Q v = 0)
    (h : ∀ n < v, n ≠ w → P n ≠ 0) :
    ∃ f g : K[X], f * derivative g - derivative f * g ≠ 0 ∧
      (∀ n, P n * f.coeff (n+1) = Q n * f.coeff n) ∧
      (∀ n, P n * g.coeff (n+1) = Q n * g.coeff n) := by
  obtain ⟨f, hf, _, _, ef⟩ := polynomial_block P Q 0 u (Nat.zero_le _)
    (by intros; omega) (fun n _ hn => h n (by omega) (by omega)) hQ
  obtain ⟨g, hg, hl, _, eg⟩ := polynomial_block P Q (w+1) v hv
    (by intro n hn; rwa [Nat.succ.inj hn]) (fun n hn hn' => h n hn' (by omega)) hR
  exact ⟨f, g, wronskian_of_blocks f g w hw hf hg hl, ef, eg⟩

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.polynomial_block
#print axioms PCurvatureLinearODE.wronskian_of_blocks
#print axioms PCurvatureLinearODE.two_blocks
