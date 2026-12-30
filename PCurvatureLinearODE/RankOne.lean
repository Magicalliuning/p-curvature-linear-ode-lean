/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.HondaBridge
import PCurvatureLinearODE.RatioWitness
import PCurvatureLinearODE.RHS
import PCurvatureLinearODE.ConstantCoefficients

/-!
Order-one homogeneous linear Lam–Litt using the rank-one arithmetic
criterion. No assumption of a complete family of other solutions.
-/
namespace PCurvatureLinearODE.Transfer
open Polynomial NumberField
open scoped PowerSeries

lemma ratio_of_rational {N : ℕ} {P Q : ℚ[X]} {g : RatFunc ℚ} (hg : g ≠ 0) (hq : Q ≠ 0)
    (he : Honda.rationalDerivative g = (N : RatFunc ℚ) *
      (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) * g) :
    HasLogRatio ((N : ℚ[X]) * P) Q := by
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  have hn : g.num ≠ 0 := by
    intro hn
    have h := RatFunc.num_div_denom g
    rw [hn, map_zero, zero_div] at h
    exact hg h.symm
  have hd : φ g.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hq' : φ Q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  refine ⟨g.num,g.denom,hn,RatFunc.denom_ne_zero g,?_⟩
  apply RatFunc.algebraMap_injective ℚ
  simp only [map_mul,map_natCast]
  have h₁ := (div_eq_iff (pow_ne_zero 2 hd)).mp he
  have h₂ : φ g.num = g * φ g.denom := (div_eq_iff hd).mp (RatFunc.num_div_denom g)
  change (N : RatFunc ℚ) * φ P * (φ g.num * φ g.denom) =
    φ Q * φ (g.num.derivative * g.denom - g.num * g.denom.derivative)
  rw [h₁,h₂]
  dsimp only [φ] at hq' ⊢
  field_simp
  <;> ring

theorem rank_one_integer {P Q : ℤ[X]} {f : ℚ⟦X⟧}
    (hQ : Q ≠ 0) (he : expand Q * PowerSeries.derivative f = expand P * f)
    {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω)
    (hf : omegaIntegral ω (PowerSeries.coeff · f)) : IsAlgebraic ℚ[X] f := by
  by_cases hf0 : f = 0
  · exact hf0.symm ▸ isAlgebraic_zero
  have hq : Q.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hQ
  by_cases hP : P = 0
  · rw [hP, map_zero, zero_mul] at he
    have heq : expand Q ≠ 0 := fun h => hq (Polynomial.coe_eq_zero_iff.mp h)
    exact (trunc_conclusions (trunc_of_derivative_zero (r := 1) (f := f)
      ((mul_eq_zero.mp he).resolve_left heq))).1
  let A : Matrix (Fin 1) (Fin 1) ℤ[X] := Matrix.of fun _ _ => P
  let Y : Matrix (Fin 1) (Fin 1) ℚ⟦X⟧ := Matrix.of fun _ _ => f
  have hy : Y.det ≠ 0 := by simpa [Matrix.det_fin_one,Y] using hf0
  have hs : ∀ i j, expand Q * PowerSeries.derivative (Y i j) =
      ∑ k, expand (A i k) * Y k j := by
    intro i j
    rw [Fin.sum_univ_one]
    exact he
  have flat := zeroCurvature_of_omegaIntegral_system Q A Y hy hs ω hω (fun _ _ => hf)
  let R := Int.castRingHom (𝓞 ℚ)
  let S := algebraMap (𝓞 ℚ) ℚ
  have hsys : Honda.systemMatrix S (A.map (Polynomial.map R)) (Q.map R) 0 0 =
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) := by
    simp only [Honda.systemMatrix,A,Matrix.map_apply,Matrix.of_apply,map_map,
      RingHom.eq_intCast' (RingHom.comp _ _)]
  have hn : Honda.systemMatrix S (A.map (Polynomial.map R)) (Q.map R) ≠ 0 := by
    intro h
    rw [h,Matrix.zero_apply] at hsys
    exact div_ne_zero (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP))
      (RatFunc.algebraMap_ne_zero hq) hsys.symm
  obtain ⟨N,g,hN,hg,hlog⟩ := Honda.power_log (K := ℚ) (A.map (Polynomial.map R)) (Q.map R)
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hQ) hn flat
  rw [hsys] at hlog
  exact algebraic_of_log_ratio hN hq he (ratio_of_rational hg hq hlog)

theorem rank_one_omega (a : ℕ → ℚ[X]) (f : ℚ⟦X⟧) (hODE : IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω ∧ omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic ℚ[X] f := by
  obtain ⟨d, hd, b, hc⟩ := clear_operator 1 a
  have e := clear_at_zero hc f hODE.2
  refine rank_one_integer (P := -b 0) (Q := b 1) (clear_ne hd hODE.1 hc) ?_ hω.1 hω.2
  rw [map_neg, neg_mul]
  simpa [Finset.sum_range_succ] using eq_neg_of_add_eq_zero_right (by
    simpa [Finset.sum_range_succ] using e :
    expand (b 0) * f + expand (b 1) * PowerSeries.derivative f = 0)

theorem rank_one_homogeneous_rhs {f : ℚ⟦X⟧} {g : MvRatFunc (Fin 2) ℚ}
    (hODE : IsSolutionOfAlgebraicODE 1 f g) (hlin : IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω ∧ omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic ℚ[X] f := by
  obtain ⟨a,ha⟩ := isSolutionOfLinearODE_of_algebraicODE hODE hlin
  exact rank_one_omega a f ha ω hω

theorem rank_one_localized {f : ℚ⟦X⟧} {g : MvRatFunc (Fin 2) ℚ}
    (hODE : IsSolutionOfAlgebraicODE 1 f g) (hlin : IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) : IsAlgebraic ℚ[X] f := by
  obtain ⟨ω,hω⟩ := integrality_implies_omega_integrality f N hN
  exact rank_one_homogeneous_rhs hODE hlin ω hω

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.rank_one_integer
#print axioms PCurvatureLinearODE.Transfer.rank_one_omega
#print axioms PCurvatureLinearODE.Transfer.rank_one_homogeneous_rhs
#print axioms PCurvatureLinearODE.Transfer.rank_one_localized
