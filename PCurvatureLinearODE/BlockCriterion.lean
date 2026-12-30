/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Blocks

/-!
A zero of P closes a block in P(n)c(n+1)=Q(n)c(n).
The block contributes one degree of freedom iff Q vanishes somewhere
on the closed interval, including its right endpoint.  No invertibility
of Q at the closing index is required.
-/
open Polynomial
namespace PCurvatureLinearODE

variable {K : Type*} [Field K] {P Q : ℕ → K} {l r : ℕ}

/-- A nonzero initial value forces a zero of Q before or at the closing
index.  The argument uses no division and does not require P to be nonzero
inside the interval. -/
theorem block_necessary (hl : l ≤ r) (hP : P r = 0)
    (c : ℕ → K) (hc : c l ≠ 0)
    (eq : ∀ n, l ≤ n → n ≤ r → P n * c (n+1) = Q n * c n) :
    ∃ n, l ≤ n ∧ n ≤ r ∧ Q n = 0 := by
  by_contra! hn
  have nz : ∀ n, l ≤ n → n ≤ r → c n ≠ 0 := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => exact fun _ => hc
    | succ i hi ih =>
      intro his e
      have he := eq i hi (by omega)
      rw [e, mul_zero] at he
      exact mul_ne_zero (hn i hi (by omega)) (ih (by omega)) he.symm
  have he := eq r hl le_rfl
  rw [hP, zero_mul] at he
  exact mul_ne_zero (hn r hl le_rfl) (nz r hl le_rfl) he.symm

/-- Inside one block every solution is a multiple of a normalized one. -/
theorem block_unique (inside : ∀ n, l ≤ n → n < r → P n ≠ 0)
    (c d : ℕ → K) (hd : d l = 1)
    (ec : ∀ n, P n * c (n+1) = Q n * c n)
    (ed : ∀ n, P n * d (n+1) = Q n * d n)
    (n : ℕ) (hl : l ≤ n) (hr : n ≤ r) : c n = c l * d n := by
  induction n, hl using Nat.le_induction with
  | base => rw [hd, mul_one]
  | succ i hi ih =>
    apply mul_left_cancel₀ (inside i hi (by omega))
    rw [ec i, ih (by omega), mul_left_comm (P i), ed i, mul_left_comm (Q i)]

theorem polynomial_block_iff (hl : l ≤ r) (start : ∀ n, n+1 = l → P n = 0)
    (inside : ∀ n, l ≤ n → n < r → P n ≠ 0) (stop : P r = 0) :
    (∃ y : K[X], y.coeff l = 1 ∧ (∀ n < l, y.coeff n = 0) ∧
      (∀ n > r, y.coeff n = 0) ∧
      ∀ n, P n * y.coeff (n+1) = Q n * y.coeff n) ↔
        ∃ n, l ≤ n ∧ n ≤ r ∧ Q n = 0 := by
  constructor
  · rintro ⟨y,hy,_,_,he⟩
    exact block_necessary hl stop y.coeff (by rw [hy]; exact one_ne_zero)
      (fun n _ _ => he n)
  · rintro ⟨n,hn,hr,hq⟩
    obtain ⟨y,hy,lo,hi,he⟩ := polynomial_block P Q l n hn start
      (fun j hj hj' => inside j hj (hj'.trans_le hr)) hq
    exact ⟨y,hy,lo,fun j hj => hi j (by omega),he⟩

end PCurvatureLinearODE
#print axioms PCurvatureLinearODE.block_necessary
#print axioms PCurvatureLinearODE.block_unique
#print axioms PCurvatureLinearODE.polynomial_block_iff
