/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvature.ReductionToIrreducible.Derivations
import PCurvatureLinearODE.GaussInterlacing
import PCurvatureLinearODE.ChallengeAudit

/-!
Unconditional closure of D02 statement #13 (`gauss_hypergeometric_interlacing_algebraic`)
with the exact signature of `ChallengeAudit`, without assuming `ScalarForm` or `Grothendieck`.
-/
noncomputable section
namespace D02Audit.Unconditional
open Polynomial PCurvatureTheory.Reduce D02Gauss _root_.D02Audit.PCurvatureLinearODE
open scoped PowerSeries

private lemma powerSeries_derivative_coe {K : Type*} [CommRing K] (f : K[X]) :
    PowerSeries.derivative (R := K) (f : K⟦X⟧) = ((Polynomial.derivative f : K[X]) : K⟦X⟧) := by
  ext n
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

private lemma algebra_D_closed_of_exists_closure {K : Type} [Field K] [CharZero K]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K⟦X⟧ Ω] [FaithfulSMul K⟦X⟧ Ω]
    [Algebra K[X] Ω] [IsScalarTower K[X] K⟦X⟧ Ω] [FaithfulSMul K[X] Ω] [CharZero Ω]
    (D : Derivation ℤ Ω Ω)
    (hD_ps : ∀ u : K⟦X⟧, D (algebraMap K⟦X⟧ Ω u) = algebraMap K⟦X⟧ Ω (PowerSeries.derivative u))
    (z : Ω) (hz : IsAlgebraic K[X] z) : IsAlgebraic K[X] (D z) := by
  classical
  have hD_poly (f : K[X]) : D (algebraMap K[X] Ω f) = algebraMap K[X] Ω f.derivative := by
    rw [IsScalarTower.algebraMap_apply K[X] K⟦X⟧ Ω, IsScalarTower.algebraMap_apply K[X] K⟦X⟧ Ω]
    change D (algebraMap K⟦X⟧ Ω (f : K⟦X⟧)) = algebraMap K⟦X⟧ Ω ((f.derivative : K[X]) : K⟦X⟧)
    rw [hD_ps, powerSeries_derivative_coe]
  -- Pick a nonzero polynomial p : (K[X])[X] of minimal natDegree vanishing at z
  have hex : ∃ n : ℕ, ∃ p : (K[X])[X], p ≠ 0 ∧ p.natDegree = n ∧ aeval z p = 0 := by
    obtain ⟨p, hp0, hpz⟩ := hz
    exact ⟨p.natDegree, p, hp0, rfl, hpz⟩
  let n₀ := Nat.find hex
  obtain ⟨p, hp0, hpdeg, hpz⟩ := Nat.find_spec hex
  have hp_min : ∀ q : (K[X])[X], q ≠ 0 → q.natDegree < n₀ → aeval z q ≠ 0 := by
    intro q hq0 hqlt hqz
    exact Nat.find_min hex hqlt ⟨q, hq0, rfl, hqz⟩
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp0 hpz
    have hc0 : p.coeff 0 ≠ 0 := fun e => hp0 (by rw [e, map_zero])
    rw [aeval_C] at hpz
    exact hc0 (FaithfulSMul.algebraMap_injective K[X] Ω (hpz.trans (map_zero _).symm))
  have hp'_ne0 : p.derivative ≠ 0 := by
    intro h0
    have hdeg0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h0
    omega
  have hp'_deg : p.derivative.natDegree < n₀ := by
    have hlt : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt (by intro h0; rw [h0] at hpdeg; omega)
    omega
  have hp'_eval_ne0 : aeval z p.derivative ≠ 0 := hp_min p.derivative hp'_ne0 hp'_deg
  -- Differentiate aeval z p = ∑ i ∈ range (n₀ + 1), algebraMap (p.coeff i) * z ^ i = 0
  have haeval_sum (q : (K[X])[X]) (m : ℕ) (hm : q.natDegree < m) :
      aeval z q = ∑ i ∈ Finset.range m, algebraMap K[X] Ω (q.coeff i) * z ^ i := by
    rw [aeval_eq_sum_range' hm]
    simp only [Algebra.smul_def]
  have hsum_p : aeval z p = ∑ i ∈ Finset.range (n₀ + 1), algebraMap K[X] Ω (p.coeff i) * z ^ i :=
    haeval_sum p (n₀ + 1) (by omega)
  have hsum_p' : aeval z p.derivative =
      ∑ i ∈ Finset.range (n₀ + 1), algebraMap K[X] Ω (p.coeff i) * ((i : Ω) * z ^ (i - 1)) := by
    rw [haeval_sum p.derivative n₀ hp'_deg]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_derivative]
    simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring
  have hD_sum : D (aeval z p) =
      (∑ i ∈ Finset.range (n₀ + 1), algebraMap K[X] Ω (p.coeff i).derivative * z ^ i) +
      aeval z p.derivative * D z := by
    rw [hsum_p, map_sum, hsum_p', Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD_poly, Derivation.leibniz_pow,
      nsmul_eq_mul, smul_eq_mul]
    ring
  rw [hpz, map_zero] at hD_sum
  have hDz_eq : D z = -(∑ i ∈ Finset.range (n₀ + 1), algebraMap K[X] Ω (p.coeff i).derivative * z ^ i) /
      aeval z p.derivative := by
    rw [eq_div_iff hp'_eval_ne0]
    linear_combination -hD_sum
  rw [hDz_eq]
  have halg_finset_sum : ∀ (S : Finset ℕ) (g : ℕ → Ω),
      (∀ i ∈ S, IsAlgebraic K[X] (g i)) → IsAlgebraic K[X] (∑ i ∈ S, g i) := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => simp [isAlgebraic_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have halg_num : IsAlgebraic K[X]
      (∑ i ∈ Finset.range (n₀ + 1), algebraMap K[X] Ω (p.coeff i).derivative * z ^ i) :=
    halg_finset_sum _ _ fun i _ => (isAlgebraic_algebraMap _).mul (hz.pow i)
  have halg_den : IsAlgebraic K[X] (aeval z p.derivative) := by
    rw [haeval_sum p.derivative n₀ hp'_deg]
    exact halg_finset_sum _ _ fun i _ => (isAlgebraic_algebraMap _).mul (hz.pow i)
  exact alg_div hp'_eval_ne0 halg_num.neg halg_den

/-- Bridge from `AllHypergeomAlg (A/D) (B/D) (C/D)` to the exact power-series statement
in `ChallengeAudit` for `hypergeomCoeff D A B C`. -/
theorem hypergeom_series_of_allHypergeomAlg {D : ℕ} (hD : 0 < D) {A B C : ℤ}
    (halg : AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  intro L _ _ s y he
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure L
  let φ := algebraMap L⟦X⟧ Ω
  let D_der : Derivation ℤ Ω Ω := .mk' E.toIntLinearMap lE
  let _ := (φ.comp (algebraMap L[X] L⟦X⟧)).toAlgebra
  have : IsScalarTower L[X] L⟦X⟧ Ω := .of_algebraMap_eq' rfl
  have : CharZero L⟦X⟧ := (PowerSeries.constantCoeff (R := L)).charZero
  have : CharZero Ω := φ.charZero_iff (FaithfulSMul.algebraMap_injective _ _) |>.mp inferInstance
  have hL (f : L[X]) : algebraMap L[X] Ω f = φ f := by
    simp [IsScalarTower.algebraMap_apply L[X] L⟦X⟧ Ω, PowerSeries.algebraMap_apply', φ]
  have : FaithfulSMul L[X] Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun f g h => by
    rw [hL, hL] at h
    exact Polynomial.coe_injective L (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω h)
  have hc (z : Ω) (hz : D_der z = 0) : IsAlgebraic L[X] z := by
    obtain ⟨p, p0, hp⟩ := lE.constant hE (Algebra.IsAlgebraic.isAlgebraic z) hz
    refine ⟨p.map Polynomial.C, by simpa using p0, ?_⟩
    rw [← hp, aeval_def, aeval_def, eval₂_map, eval₂_map]
    congr 1
    exact RingHom.ext fun a => by simp only [RingHom.comp_apply, hL, coe_C, φ]
  have hDalg : ∀ z : Ω, IsAlgebraic L[X] z → IsAlgebraic L[X] (D_der z) :=
    algebra_D_closed_of_exists_closure Ω D_der hE
  let x : L⟦X⟧ := PowerSeries.X + PowerSeries.C s
  have hx_alg : IsAlgebraic L[X] (φ x) := by
    have : φ x = algebraMap L[X] Ω (Polynomial.X + Polynomial.C s) := by
      rw [hL]; simp [x]
    rw [this]; exact isAlgebraic_algebraMap _
  have hDx : D_der (φ x) = 1 := (hE x).trans (by simp [x])
  rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω)]
  refine halg Ω L[X] D_der hc hDalg (φ x) (φ y) hx_alg hDx ?_
  have hD_y : D_der (φ y) = φ (PowerSeries.derivative y) := hE y
  have hDD_y : D_der (D_der (φ y)) = φ (PowerSeries.derivative (PowerSeries.derivative y)) := by
    rw [hD_y]; exact hE (PowerSeries.derivative y)
  have htaylor (f : ℤ[X]) :
      (Polynomial.taylor s (f.map (Int.castRingHom L)) : L⟦X⟧) =
        Polynomial.aeval x (f.map (Int.castRingHom L)) := by
    have h1 : Polynomial.taylor s (f.map (Int.castRingHom L)) =
        (f.map (Int.castRingHom L)).comp (Polynomial.X + Polynomial.C s) := rfl
    rw [h1]
    have hcomp : ∀ p : L[X],
        ((p.comp (Polynomial.X + Polynomial.C s) : L[X]) : L⟦X⟧) =
          Polynomial.aeval (PowerSeries.X + PowerSeries.C s : L⟦X⟧) p := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        rw [Polynomial.C_comp, Polynomial.aeval_C, Polynomial.coe_C]; rfl
      | add p q hp hq =>
        rw [Polynomial.add_comp, Polynomial.coe_add, map_add, hp, hq]
      | monomial n a _ =>
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
          Polynomial.coe_C, Polynomial.coe_C, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        rfl
    simpa [x] using hcomp (f.map (Int.castRingHom L))
  have hphi_eq := congrArg φ he
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hypergeomCoeff, Function.iterate_succ_apply, Function.iterate_zero_apply,
    htaylor, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_natCast, Int.coe_castRingHom,
    map_add, map_mul, map_sub, map_one, map_zero, map_pow, map_neg, map_intCast, map_natCast,
    aeval_C, aeval_X] at hphi_eq
  rw [← hD_y, ← hDD_y] at hphi_eq
  -- Divide by (D : Ω) ^ 2 ≠ 0!
  unfold HypergeomEq
  have hDne : (D : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hD2 : (D : Ω) ^ 2 ≠ 0 := pow_ne_zero 2 hDne
  apply mul_left_cancel₀ hD2
  rw [mul_zero]
  push_cast
  field_simp [hDne]
  linear_combination hphi_eq

/-- **Unconditional D02 #13 (`gauss_hypergeometric_interlacing_algebraic`)**:
Exact signature of `D02Audit.PCurvatureLinearODE.gauss_hypergeometric_interlacing_algebraic`
with `ScalarForm` removed completely. -/
theorem gauss_hypergeometric_interlacing_algebraic
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  hypergeom_series_of_allHypergeomAlg (by have := hI.1; omega)
    (allHypergeomAlg_of_interlacing hI)

end D02Audit.Unconditional
#print axioms D02Audit.Unconditional.gauss_hypergeometric_interlacing_algebraic
