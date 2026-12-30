/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the initial regularity and solution predicates of The Formal Conjectures Authors.
-/
module

import PCurvatureLinearODE.OrdinaryPoint

/-!
Common ordinary operator for a rational homogeneous linear RHS. All
solutions of the same rational equation use the very same coefficients.
-/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial
open scoped PowerSeries

variable {n : ℕ} {g : MvRatFunc (Fin (n+1)) ℚ}

private lemma specialized_constant {ι : Type*} (pt : ι → ℚ⟦X⟧) (q : MvPolynomial ι ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval pt q) =
      q.eval (PowerSeries.constantCoeff ∘ pt) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,MvPolynomial.aeval_X,MvPolynomial.eval_X,Function.comp_apply]

theorem common_ordinary_operator {u : ℚ⟦X⟧} (hu : IsSolutionOfAlgebraicODE n u g)
    (hlin : IsLinearHomogeneousRHS n g) :
    ∃ a : ℕ → ℚ[X], (a n).coeff 0 ≠ 0 ∧ ∀ f, IsSolutionOfAlgebraicODE n f g →
      ∑ i ∈ Finset.range (n+1), (a i : PowerSeries ℚ) * PowerSeries.derivative^[i] f = 0 := by
  obtain ⟨q₀, b, hq₀, hg2⟩ := ordinary_presentation hu hlin
  let a : ℕ → ℚ[X] := fun i =>
    if h : i < n then -b ⟨i, h⟩
    else if i = n then q₀
    else 0
  refine ⟨a, by simp [a,hq₀], ?_⟩
  intro f hODE
  obtain ⟨p,q',hg1,hq'_eval,heq⟩ := hODE
  have hq₀_ne : q₀ ≠ 0 := fun h => hq₀ (by rw [h,coeff_zero])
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
    rw [← specialized_constant pt q', h, map_zero]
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

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.common_ordinary_operator
