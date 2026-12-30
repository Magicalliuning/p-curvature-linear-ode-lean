/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
The MvRatFunc abbreviation and IsSolutionOfAlgebraicODE are adapted
from Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
FormalConjecturesForMathlib/FieldTheory/MvRatFunc/Defs.lean
and FormalConjectures/LittProblems/1.lean, commit
afa871bc41c37d66121cea679f4e2c3553ac5e7a. Local namespace, Lean 4.34.1.
-/
import PCurvatureLinearODE.Linear
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-! The rational function representation used to certify regularity at
the initial point can differ from the homogeneous linear presentation.
Only the first denominator needs a nonzero value at the initial point. -/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries

abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

def IsSolutionOfAlgebraicODE (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  let pt : Fin (n + 1) → PowerSeries ℚ :=
    Fin.cases PowerSeries.X (fun i : Fin n ↦ PowerSeries.derivative^[i.val] f)
  ∃ p q : MvPolynomial (Fin (n + 1)) ℚ,
    g = (algebraMap _ _ p) / (algebraMap _ _ q) ∧
    q.eval (PowerSeries.constantCoeff ∘ pt) ≠ 0 ∧
    PowerSeries.derivative^[n] f * MvPolynomial.aeval pt q = MvPolynomial.aeval pt p

noncomputable def polyToMv (n : ℕ) : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))

/-- A rational function $g \in \mathbb{Q}(z, y_0, \dots, y_{n-1})$ is homogeneous linear in
$(y_0, \dots, y_{n-1})$ if $g = (\sum_{i=0}^{n-1} b_i(z) y_i) / q(z)$ with $q, b_i \in \mathbb{Q}[z]$
and $q \neq 0$. -/
def IsLinearHomogeneousRHS (n : ℕ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  ∃ (q : Polynomial ℚ) (b : Fin n → Polynomial ℚ), q ≠ 0 ∧
    g = algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (∑ i : Fin n, polyToMv n (b i) * MvPolynomial.X i.succ) /
        algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (polyToMv n q)

private lemma constant_eval {ι : Type*} (pt : ι → ℚ⟦X⟧) (q : MvPolynomial ι ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval pt q) =
        q.eval (PowerSeries.constantCoeff ∘ pt) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Function.comp_apply]

lemma isSolutionOfLinearODE_of_algebraicODE {n : ℕ} {f : PowerSeries ℚ}
    {g : MvRatFunc (Fin (n + 1)) ℚ}
    (hODE : IsSolutionOfAlgebraicODE n f g)
    (hlin : IsLinearHomogeneousRHS n g) :
    ∃ a : ℕ → ℚ[X], IsSolutionOfLinearODE n a f := by
  rcases hODE with ⟨p, q', hg1, hq'_eval, heq⟩
  rcases hlin with ⟨q₀, b, hq₀_ne, hg2⟩
  let pt : Fin (n + 1) → PowerSeries ℚ :=
    Fin.cases PowerSeries.X (fun i : Fin n => PowerSeries.derivative^[i.val] f)
  let P₀ : MvPolynomial (Fin (n + 1)) ℚ := ∑ i : Fin n, polyToMv n (b i) * MvPolynomial.X i.succ
  let Q₀ : MvPolynomial (Fin (n + 1)) ℚ := polyToMv n q₀
  have haeval_poly (u : ℚ[X]) :
      MvPolynomial.aeval pt (polyToMv n u) = (u : PowerSeries ℚ) := by
    have h : (MvPolynomial.aeval pt).comp (polyToMv n) =
        (coeToPowerSeries.algHom ℚ : ℚ[X] →ₐ[ℚ] ℚ⟦X⟧) := by
      apply Polynomial.algHom_ext
      simp [polyToMv, pt]
    simpa using AlgHom.congr_fun h u
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h
    have hx : (q₀ : ℚ⟦X⟧) = 0 := (haeval_poly q₀).symm.trans
      (by change MvPolynomial.aeval pt Q₀ = 0; rw [h, map_zero])
    apply hq₀_ne
    ext k
    simpa only [Polynomial.coeff_coe, map_zero, Polynomial.coeff_zero] using congrArg (PowerSeries.coeff k) hx
  have hq'_ne : q' ≠ 0 := by
    intro h0
    exact hq'_eval (by simp [h0])
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
  have hq'_alg : algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ) q' ≠ 0 :=
    fun h => hq'_ne (hinj (by simpa using h))
  have hQ₀_alg : algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ) Q₀ ≠ 0 :=
    fun h => hQ₀_ne (hinj (by simpa using h))
  have hfrac : algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ) (p * Q₀) =
      algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ) (P₀ * q') := by
    rw [map_mul, map_mul]
    have heq_g : algebraMap _ (MvRatFunc (Fin (n + 1)) ℚ) p /
          algebraMap _ (MvRatFunc (Fin (n + 1)) ℚ) q' =
        algebraMap _ (MvRatFunc (Fin (n + 1)) ℚ) P₀ /
          algebraMap _ (MvRatFunc (Fin (n + 1)) ℚ) Q₀ := hg1.symm.trans hg2
    exact (div_eq_div_iff hq'_alg hQ₀_alg).mp heq_g
  have hpoly : p * Q₀ = P₀ * q' := hinj hfrac
  have haeval_q'_ne : MvPolynomial.aeval pt q' ≠ 0 := by
    intro h
    apply hq'_eval
    rw [← constant_eval pt q', h, map_zero]
  have haeval_eq : PowerSeries.derivative^[n] f * MvPolynomial.aeval pt Q₀ =
      MvPolynomial.aeval pt P₀ := by
    have h1 := congrArg (MvPolynomial.aeval pt) hpoly
    simp only [map_mul] at h1
    rw [← heq] at h1
    have h2 : (PowerSeries.derivative^[n] f * MvPolynomial.aeval pt Q₀) * MvPolynomial.aeval pt q' =
        MvPolynomial.aeval pt P₀ * MvPolynomial.aeval pt q' := by
      calc (PowerSeries.derivative^[n] f * MvPolynomial.aeval pt Q₀) * MvPolynomial.aeval pt q'
          = (PowerSeries.derivative^[n] f * MvPolynomial.aeval pt q') * MvPolynomial.aeval pt Q₀ := by ring
        _ = MvPolynomial.aeval pt P₀ * MvPolynomial.aeval pt q' := h1
    exact mul_right_cancel₀ haeval_q'_ne h2
  let a : ℕ → ℚ[X] := fun i =>
    if h : i < n then -b ⟨i, h⟩
    else if i = n then q₀
    else 0
  refine ⟨a, by simp [a, hq₀_ne], ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range]
  have hQ₀_ev : MvPolynomial.aeval pt Q₀ = (q₀ : PowerSeries ℚ) := haeval_poly q₀
  have hP₀_ev : MvPolynomial.aeval pt P₀ =
      ∑ i : Fin n, (b i : PowerSeries ℚ) * PowerSeries.derivative^[i.val] f := by
    simp [P₀, map_sum, map_mul, haeval_poly, pt]
  rw [hQ₀_ev, hP₀_ev] at haeval_eq
  have hsum_neg :
      ∑ i : Fin n, (a i.val : PowerSeries ℚ) * PowerSeries.derivative^[i.val] f =
      -(∑ i : Fin n, (b i : PowerSeries ℚ) * PowerSeries.derivative^[i.val] f) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a, i.isLt]
  rw [hsum_neg]
  simp only [a, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  rw [mul_comm (q₀ : PowerSeries ℚ), haeval_eq]
  ring

theorem linear_lam_litt_order_one_algebraic_ode_omega
    (hGK : SystemCriterion)
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : IsSolutionOfAlgebraicODE 1 f g)
    (hlin : IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω ∧ omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := by
  obtain ⟨a, ha⟩ := isSolutionOfLinearODE_of_algebraicODE hODE hlin
  exact linear_lam_litt_order_one_omega hGK a f ha ω hω

theorem linear_lam_litt_order_one_algebraic_ode_integrality
    (hGK : SystemCriterion)
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : IsSolutionOfAlgebraicODE 1 f g)
    (hlin : IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := by
  obtain ⟨a, ha⟩ := isSolutionOfLinearODE_of_algebraicODE hODE hlin
  exact linear_lam_litt_order_one_integrality hGK a f ha N hN

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.isSolutionOfLinearODE_of_algebraicODE
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_order_one_algebraic_ode_omega
#print axioms PCurvatureLinearODE.Transfer.linear_lam_litt_order_one_algebraic_ode_integrality
