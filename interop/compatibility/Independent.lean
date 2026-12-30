/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

import compatibility.ScalarCompletion

/-!
Only the auxiliary columns need an independence check. If the unknown
column lies in their span, the ordinary-point initial values recover
the relation over the rational constants. Otherwise the square completion
argument applies.
-/
namespace D02Ordinary
open Matrix PowerSeries PCurvatureTheory PCurvatureTheory.Reduce
open PCurvatureLinearODE.Transfer
open scoped Polynomial

variable {r : ℕ}

def IndependentExcept (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧) (j : Fin r) : Prop :=
  ∀ v : Fin r → ℚ, v j = 0 → (Y.map constantCoeff) *ᵥ v = 0 → v = 0

theorem ordinary_independent (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q.coeff 0 ≠ 0) (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧)
    (he : ∀ i k, PCurvatureLinearODE.Transfer.expand q * derivative (Y i k) =
      ∑ a, PCurvatureLinearODE.Transfer.expand (A i a) * Y a k)
    (j : Fin r) (hind : IndependentExcept Y j)
    (known : ∀ i k, k ≠ j → IsAlgebraic ℚ[X] (Y i k))
    (ω : Nat.Primes → ℤ) (hs : omegaSuperlinear ω)
    (hi : ∀ i, omegaIntegral ω (coeff · (Y i j))) :
    ∀ i, IsAlgebraic ℚ[X] (Y i j) := by
  by_cases h : Y.det ≠ 0
  · exact fun i => ordinary_complete q A hq Y h he j known ω hs hi i j
  let φ := Int.castRingHom ℚ
  let S : Sys ℚ (Fin r) := ⟨q.map φ, A.map (Polynomial.map φ), by
    rw [Polynomial.coeff_map, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff φ φ.injective_int).mpr hq⟩
  have sy : S.Solves Y := Matrix.ext he
  have h0 : (Y.map constantCoeff).det = 0 := by
    change (constantCoeff.mapMatrix Y).det = 0
    rw [← RingHom.map_det,not_ne_iff.mp h,map_zero]
  obtain ⟨v,hv,hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have vj : v j ≠ 0 := fun e => hv (hind v e hM)
  have rel : Y *ᵥ (fun k => C (v k)) = 0 := by
    have hm : ((Y.map constantCoeff).map C) *ᵥ (fun k => C (v k)) = 0 := by
      funext i
      have eq := congrArg C (congrFun hM i)
      simpa [Matrix.mulVec,dotProduct,map_sum] using eq
    rw [sy.eq_fund_mul,← Matrix.mulVec_mulVec,hm,Matrix.mulVec_zero]
  intro i
  have e : ∑ k, Y i k * C (v k) = 0 := congrFun rel i
  rw [← Finset.add_sum_erase _ (fun k => Y i k * C (v k)) (Finset.mem_univ j)] at e
  have hvj : C (v j) ≠ (0 : ℚ⟦X⟧) :=
    fun hc => vj (PowerSeries.C_injective (hc.trans (map_zero _).symm))
  have hc (k : Fin r) : C (v k) ∈ alg ℚ := by
    rw [← Polynomial.coe_C]
    exact coe_mem_alg _
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hvj) (hc j)
  rw [mul_comm,eq_neg_of_add_eq_zero_left e]
  exact (alg ℚ).neg_mem ((alg ℚ).sum_mem fun k hk =>
    (alg ℚ).mul_mem (known i k (Finset.mem_erase.mp hk).1) (hc k))

theorem scalar_independent {r : ℕ} (a : ℕ → ℚ[X]) (ha : (a r).coeff 0 ≠ 0)
    (f : Fin r → ℚ⟦X⟧) (j : Fin r)
    (he : ∀ k, ∑ i ∈ Finset.range (r+1), (a i : ℚ⟦X⟧) * derivative^[i] (f k) = 0)
    (hind : IndependentExcept (Matrix.of fun i k : Fin r => derivative^[i.val] (f k)) j)
    (hknown : ∀ k, k ≠ j → IsAlgebraic ℚ[X] (f k))
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (coeff · (f j))) : IsAlgebraic ℚ[X] (f j) := by
  obtain ⟨d,hd,b,hb⟩ := clear_operator r a
  have hq : (b r).coeff 0 ≠ 0 := by
    intro h
    have e := congrArg (fun p : ℚ[X] => p.coeff 0) (hb r le_rfl)
    rw [Polynomial.coeff_map,h,map_zero,Polynomial.coeff_C_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) ha e.symm
  let Y := Matrix.of fun i k : Fin r => derivative^[i.val] (f k)
  have hk (k) (h : k ≠ j) (m : ℕ) : IsAlgebraic ℚ[X] (derivative^[m] (f k)) := by
    induction m with
    | zero => exact hknown k h
    | succ m ih => rw [Function.iterate_succ_apply']; exact derivative_alg ih
  exact ordinary_independent (b r) (companion r b) hq Y
    (fun i k => companion_solves (a := b) PCurvatureLinearODE.Transfer.expand
      derivative (clear_at_zero hb (f k) (he k)) i)
    j hind (fun i k h => hk k h i.val) _ (shift hω r) (fun i => integral_jet hint i.isLt.le)
    ⟨0,Nat.zero_lt_of_lt j.isLt⟩

end D02Ordinary
#print axioms D02Ordinary.ordinary_independent
#print axioms D02Ordinary.scalar_independent
