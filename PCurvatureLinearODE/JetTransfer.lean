/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Higher
import PCurvatureLinearODE.JetMatrix

/-! A finite criterion for p-curvature, with a different consequence
for a single nonzero column. -/
noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial Matrix Jets
open scoped PowerSeries
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {p N m d : ℕ} [Fact p.Prime]

def expand : ℤ[X] →+* ℚ⟦X⟧ :=
  coeToPowerSeries.ringHom.comp (mapRingHom (Int.castRingHom ℚ))

lemma expand_coeff (u : ℤ[X]) (n : ℕ) :
    PowerSeries.coeff n (expand u) = (u.coeff n : ℚ) := by
  change PowerSeries.coeff n ((u.map (Int.castRingHom ℚ)) : ℚ⟦X⟧) = _
  rw [Polynomial.coeff_coe, coeff_map]; rfl

lemma bounded_expand (u : ℤ[X]) : Bounded p N (expand u) := by
  intro k _
  rw [expand_coeff]
  exact padicNorm.of_int _

lemma coeff_dvd (u : ℤ[X]) (hu : u.natDegree ≤ N) (hs : Small p N (expand u)) :
    ∀ k, (p : ℤ) ∣ u.coeff k := by
  intro k
  by_cases hk : k ≤ N
  · have he := hs k hk
    rw [expand_coeff] at he
    exact (padicNorm.int_lt_one_iff _).mp he
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k)]
    exact dvd_zero _

lemma small_image (q : ℤ[X]) (A : Matrix ι ι ℤ[X]) (Y : Matrix ι κ ℚ⟦X⟧)
    (hsol : ∀ i j, expand q * PowerSeries.derivative (Y i j) =
      ∑ l, expand (A i l) * Y l j)
    (hY : ∀ i j, ∀ k ≤ N+p, Nat.Coprime (PowerSeries.coeff k (Y i j)).den p) :
    ∀ i j, Small p N (((higher q A p).map expand * Y) i j) := by
  have hf (u : ℤ[X]) : PowerSeries.derivative (expand u) = expand (derivative u) := by
    change PowerSeries.derivative ((u.map (Int.castRingHom ℚ)) : ℚ⟦X⟧) =
      (((derivative u).map (Int.castRingHom ℚ)) : ℚ⟦X⟧)
    rw [PowerSeries.derivative_coe, derivative_map]
  have hh : expand q ^ p • Y.map (PowerSeries.derivative (R := ℚ))^[p] =
      (higher q A p).map expand * Y :=
    higher_solves (q := q) (A := A) (Y := Y) expand
      (PowerSeries.derivative (R := ℚ)).toLinearMap.toAddMonoidHom
      (fun a b => by simp) hf (Matrix.ext hsol) p
  intro i j
  rw [← hh, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_pow]
  exact (bounded_expand _).mul_small (Bounded.derivative_p (of_coprime (hY i j)))

/-- Precision p*d + m + p suffices for a fundamental matrix of order m. -/
theorem full_rank (q : ℤ[X]) (A : Matrix ι ι ℤ[X]) (Y : Matrix ι ι ℚ⟦X⟧)
    (hq : q.natDegree ≤ d) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (hsol : ∀ i j, expand q * PowerSeries.derivative (Y i j) =
      ∑ l, expand (A i l) * Y l j)
    (hY : ∀ i j, ∀ k ≤ p*d+m+p, Nat.Coprime (PowerSeries.coeff k (Y i j)).den p)
    (h0 : ∀ k < m, PowerSeries.coeff k Y.det = 0)
    (hm : padicNorm p (PowerSeries.coeff m Y.det) = 1) :
    ZeroCurvature q A p := by
  have hb (i j) : Bounded p (p*d+m) (Y i j) :=
    of_coprime fun k hk => hY i j k (by omega)
  have hs := right_cancel (small_image q A Y hsol hY) hb h0 hm
  exact fun i j => coeff_dvd _ (natDegree_higher_le hq hA p i j) (hs i j)

/-- A single nonzero column suffices to force the determinant of the
curvature numerator to vanish modulo p. This conclusion is weaker in
rank greater than one. -/
theorem one_column (q : ℤ[X]) (A : Matrix ι ι ℤ[X]) (Y : Matrix ι κ ℚ⟦X⟧)
    (hdeg : (higher q A p).det.natDegree ≤ N)
    (hsol : ∀ i j, expand q * PowerSeries.derivative (Y i j) =
      ∑ l, expand (A i l) * Y l j)
    (hY : ∀ i j, ∀ k ≤ N+m+p, Nat.Coprime (PowerSeries.coeff k (Y i j)).den p)
    (i : ι) (j : κ) (h0 : ∀ k < m, PowerSeries.coeff k (Y i j) = 0)
    (hm : padicNorm p (PowerSeries.coeff m (Y i j)) = 1) :
    ∀ k, (p : ℤ) ∣ (higher q A p).det.coeff k := by
  have hb : Bounded p (N+m) (Y i j) := of_coprime fun k hk => hY i j k (by omega)
  have hs := single_column (small_image q A Y hsol hY) (fun _ _ => bounded_expand _) i j hb h0 hm
  apply coeff_dvd _ hdeg
  rw [RingHom.map_det]
  exact hs

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.full_rank
#print axioms PCurvatureLinearODE.Transfer.one_column
