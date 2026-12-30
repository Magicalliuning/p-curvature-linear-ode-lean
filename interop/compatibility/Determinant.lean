/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The two determinant differentiation lemmas are adapted from
constantterm/gln PCurvature/Units/OperatorAction/CharacteristicPolynomial.lean
at 9924a353b78b2920c20fdf585ae0e302d6206451.
-/
module

import PCurvatureLinearODE.RankOne
import PCurvatureLinearODE.JetMatrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.MapCoeffs

namespace D02Det
open Matrix Polynomial Finset
open scoped PowerSeries
open PCurvatureLinearODE.Transfer PCurvatureLinearODE.Jets

variable {R S κ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] [DecidableEq κ]

theorem sum_det_updateRow (A B : Matrix κ κ S) : ∑ a, (A.updateRow a (B a)).det = (B * A.adjugate).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]; rfl

theorem derivation_det (d : Derivation R S S) (A : Matrix κ κ S) : d A.det = (A.map d * A.adjugate).trace := by
  have (f : κ → S) (s : Finset κ) : d (∏ i ∈ s, f i) = ∑ a ∈ s, ∏ i ∈ s, if i = a then d (f a) else f i := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [prod_insert ha, sum_insert ha, d.leibniz, ih, smul_eq_mul, mul_sum, ite_true]
      rw [add_comm, mul_comm]
      refine congr(_ * $(prod_congr rfl fun i hi => ?_) + $(sum_congr rfl fun i hi => ?_)) <;> rw [ite_eq_right (by grind)]
  rw [← sum_det_updateRow, ← det_transpose]
  simp only [← det_transpose (A.updateRow _ _)]
  simp only [det_apply, map_sum, Units.smul_def, map_zsmul, this, Finset.smul_sum, transpose_apply, updateRow_apply, Matrix.map_apply]
  rw [Finset.sum_comm]; congr! 5 with a _ σ _ i _ h
  rw [h]

theorem den_coprime_of_bounded {p : ℕ} (hp : p.Prime) (q : ℚ)
    (hq : padicNorm p q ≤ 1) : q.den.Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hn
  have hdiv := of_not_not (fun h => hn (hp.coprime_iff_not_dvd.mpr h).symm)
  have hnum : ¬(p : ℤ) ∣ q.num := by
    rw [Int.natCast_dvd]
    exact hp.coprime_iff_not_dvd.mp (q.reduced.symm.coprime_dvd_left hdiv)
  have hden := (padicNorm.nat_lt_one_iff (p := p) _).mpr hdiv
  have he : q * (q.den : ℚ) = q.num :=
    (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp q.num_div_den.symm
  have hlt : padicNorm p (q * q.den) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right hq (padicNorm.nonneg _)).trans_lt (by rwa [one_mul])
  rw [he] at hlt
  exact hnum ((padicNorm.int_lt_one_iff _).mp hlt)

variable {r : ℕ}

theorem determinant_integral {Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧} {ω : Nat.Primes → ℤ}
    (hi : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    omegaIntegral ω (PowerSeries.coeff · Y.det) := by
  intro p n hn
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hb (i j) : Bounded p n (Y i j) :=
    of_coprime fun k hk => hi i j p k (le_trans (by exact_mod_cast hk) hn)
  exact den_coprime_of_bounded p.2 _ ((minors hb).1 n le_rfl)

theorem determinant_algebraic (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q ≠ 0) (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧)
    (hY : PCurvatureLinearODE.Transfer.expand q • Y.map PowerSeries.derivative =
      A.map PCurvatureLinearODE.Transfer.expand * Y)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hi : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    IsAlgebraic ℚ[X] Y.det := by
  refine rank_one_integer (P := A.trace) hq ?_ hω (determinant_integral hi)
  rw [derivation_det, ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, hY,
    Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul]
  simp only [smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  exact mul_comm _ _

end D02Det
#print axioms D02Det.determinant_integral
#print axioms D02Det.determinant_algebraic
