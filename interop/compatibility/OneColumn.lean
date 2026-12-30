/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The transfer uses the algebraic and almost-integral subrings, Leibniz
rule and integration theorem of constantterm/gln at 9924a353b78b.
-/
module

import compatibility.Determinant
import compatibility.Almost
import PCurvature.ReductionToIrreducible.StableProjector

/-!
Recovering one column by variation of constants. If all the other
columns are algebraic, one rational logarithmic derivative (that of
the determinant) and one integration step suffice. No scalar or system
p-curvature theorem appears as a hypothesis.
-/
namespace D02Ordinary
open Matrix PowerSeries PCurvatureTheory PCurvatureTheory.Reduce
open scoped Polynomial

variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℚ⟦X⟧

private lemma c_alg (c : ℚ) : C c ∈ alg ℚ := by
  rw [← Polynomial.coe_C]
  exact coe_mem_alg _

private lemma c_int (c : ℚ) : AlmostIntegral (C c) := by
  rw [← Polynomial.coe_C]
  exact AlmostIntegral.coe fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).2 (.of_finite ℚ _)

private theorem inv_over_alg (Z : Mat) (hZ : Over (alg ℚ) Z) (hu : IsUnit Z.det) :
    Over (alg ℚ) Z⁻¹ := by
  obtain ⟨hd, ha⟩ := Den.det_adjugate_mem hZ
  apply Over.of_smul (d := Z.det) _ hu.ne_zero hd
  rw [Matrix.inv_def,smul_smul,Ring.mul_inverse_cancel _ hu,one_smul]
  exact ha

private theorem inv_over_int (Z : Mat) (hZ : Over (AlmostIntegral.subring ℚ) Z)
    (hu : IsUnit Z.det) : Over (AlmostIntegral.subring ℚ) Z⁻¹ := by
  obtain ⟨hd,ha⟩ := Den.det_adjugate_mem hZ
  rw [Matrix.inv_def, (PowerSeries.eq_inv_iff_mul_eq_one (hu.map _).ne_zero).2
    (Ring.inverse_mul_cancel _ hu)]
  exact fun i j => (AlmostIntegral.inv hd).mul (ha i j)

private lemma replace_det (Y Z : Mat) (j : Fin r)
    (he : ∀ i k, k ≠ j → Z i k = Y i k) (hu : IsUnit Z.det) :
    Z.det * (Z⁻¹ * Y) j j = Y.det := by
  have hr : Z.updateCol j (fun i => Y i j) = Y := by
    apply Matrix.ext
    intro i k
    by_cases h : k = j
    · subst k; rw [Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne h, he i k h]
  have hh : Z.det • Z⁻¹ = Z.adjugate := by
    rw [Matrix.inv_def,smul_smul,Ring.mul_inverse_cancel _ hu,one_smul]
  calc
    _ = (Z.det • (Z⁻¹ * Y)) j j := rfl
    _ = (Z.adjugate * Y) j j := by rw [← Matrix.smul_mul,hh]
    _ = Z.cramer (fun i => Y i j) j := by rw [Matrix.cramer_eq_adjugate_mulVec]; rfl
    _ = Y.det := by rw [Matrix.cramer_apply,hr]

theorem complete_column (Y A : Mat) (q : ℚ⟦X⟧)
    (hq : q ≠ 0) (hqa : q ∈ alg ℚ) (ha : Over (alg ℚ) A)
    (he : q • Y.map derivative = A * Y)
    (hu : IsUnit Y.det) (hdet : IsAlgebraic ℚ[X] Y.det)
    (hint : Over (AlmostIntegral.subring ℚ) Y)
    (j : Fin r) (known : ∀ i k, k ≠ j → IsAlgebraic ℚ[X] (Y i k)) :
    Over (alg ℚ) Y := by
  let Z := Y.updateCol j (fun i => C (constantCoeff (Y i j)))
  have z (i k : Fin r) (h : k ≠ j) : Z i k = Y i k := Matrix.updateCol_ne h
  have zj (i : Fin r) : Z i j = C (constantCoeff (Y i j)) := Matrix.updateCol_self
  have hZ : Over (alg ℚ) Z := by
    intro i k
    by_cases h : k = j
    · subst k; rw [zj]; exact c_alg _
    · rw [z i k h]; exact known i k h
  have iZ : Over (AlmostIntegral.subring ℚ) Z := by
    intro i k
    by_cases h : k = j
    · subst k; rw [zj]; exact c_int _
    · rw [z i k h]; exact hint i k
  have zunit : IsUnit Z.det := by
    have h : constantCoeff.mapMatrix Z = constantCoeff.mapMatrix Y := by
      apply Matrix.ext
      intro i k
      by_cases e : k = j
      · subst k; simp [Z]
      · simp [Z, e]
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, h, ← RingHom.map_det]
    exact hu.map _
  let H := Z⁻¹ * Y
  have eq : Z * H = Y := Matrix.mul_nonsing_inv_cancel_left _ _ zunit
  have hj : H j j ∈ alg ℚ :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero zunit.ne_zero)
      (Den.det_adjugate_mem hZ).1 (by rw [show Z.det * H j j = Y.det from replace_det Y Z j z zunit]; exact hdet)
  let E := A * Z - q • Z.map derivative
  have evan (i k : Fin r) (hne : k ≠ j) : E i k = 0 := by
    have e := congrFun₂ he i k
    simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.mul_apply,smul_eq_mul] at e
    simp only [E,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.mul_apply,
      smul_eq_mul,fun a => z a k hne,e,sub_self]
  have ej (i : Fin r) : E i j ∈ alg ℚ := by
    simp only [E,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,zj,derivative_C,
      smul_zero,sub_zero]
    exact (ha.mul hZ) i j
  have eH : q • H.map derivative = Z⁻¹ * (E * H) := by
    have e : q • (Z * H).map derivative = A * (Z * H) := by rwa [eq]
    rw [Reduce.leibniz,smul_add] at e
    rw [show E * H = Z * (q • H.map derivative) by
      rw [show E = A * Z - q • Z.map derivative from rfl, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.smul_mul, ← e, add_sub_cancel_left, Matrix.mul_smul]]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ zunit]
  have deriv_j (i : Fin r) : derivative (H i j) ∈ alg ℚ := by
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hq) hqa
    change (q • H.map derivative) i j ∈ alg ℚ
    rw [eH,Matrix.mul_apply]
    refine (alg ℚ).sum_mem fun k _ => mul_mem (inv_over_alg Z hZ zunit i k) ?_
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · exact mul_mem (ej k) hj
    · intro t _ hne; rw [evan k t hne,zero_mul]
    · simp
  have ih : Over (AlmostIntegral.subring ℚ) H := (inv_over_int Z iZ zunit).mul hint
  intro i k
  by_cases e : k = j
  · subst k
    rw [← eq,Matrix.mul_apply]
    exact (alg ℚ).sum_mem fun a _ => mul_mem (hZ i a) (AlmostIntegral.isAlgebraic (ih a j) (deriv_j a))
  · exact known i k e

end D02Ordinary
#print axioms D02Ordinary.complete_column
