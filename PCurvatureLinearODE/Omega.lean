/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.JetTransfer
import PCurvatureLinearODE.Precision

noncomputable section
namespace PCurvatureLinearODE.Transfer
open Polynomial Matrix Filter
open scoped PowerSeries

variable {r : ℕ} {κ : Type*} {ω : Nat.Primes → ℤ}

private lemma precision (f : ℚ⟦X⟧) (hf : f ≠ 0)
    (Y : Matrix (Fin r) κ ℚ⟦X⟧)
    (hω : omegaSuperlinear ω)
    (hY : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) (C : ℕ) :
    ∃ m p₀ : ℕ, (∀ k < m, PowerSeries.coeff k f = 0) ∧
      ∀ p ≥ p₀, p.Prime → padicNorm p (PowerSeries.coeff m f) = 1 ∧
      ∀ i j, ∀ k ≤ p*C+m+p, Nat.Coprime (PowerSeries.coeff k (Y i j)).den p := by
  classical
  have ex : ∃ m : ℕ, PowerSeries.coeff m f ≠ 0 := by
    by_contra! hall
    exact hf (PowerSeries.ext fun n => by simpa using hall n)
  let m := Nat.find ex
  let x := PowerSeries.coeff m f
  obtain ⟨p₁,hp₁⟩ := eventually_ge_linear hω (C+1) m
  refine ⟨m, p₁ + x.num.natAbs + x.den + 1,
    fun k hk => of_not_not (Nat.find_min ex hk), fun p hp hprime => ?_⟩
  let : Fact p.Prime := ⟨hprime⟩
  have hx : x ≠ 0 := Nat.find_spec ex
  refine ⟨unit_large (x := x) hx (by omega) (by omega), fun i j k hk => ?_⟩
  apply hY i j ⟨p,hprime⟩ k
  refine le_trans ?_ (hp₁ ⟨p,hprime⟩ (by change p₁ ≤ p; omega))
  apply Int.ofNat_le.mpr
  change k ≤ (C+1)*p+m
  rw [add_mul, one_mul, mul_comm C p]
  omega

private lemma degreeBound (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X]) :
    ∃ d, q.natDegree ≤ d ∧ ∀ i j, (A i j).natDegree ≤ d := by
  let b (x : Fin r × Fin r) := (A x.1 x.2).natDegree
  exact ⟨max q.natDegree (Finset.univ.sup b), le_max_left _ _, fun i j =>
    (Finset.le_sup (f := b) (Finset.mem_univ (i,j))).trans (le_max_right _ _)⟩

theorem zero_curvature_of_fundamental_matrix
    (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X]) (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧)
    (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, expand q * PowerSeries.derivative (Y i j) =
      ∑ l, expand (A i l) * Y l j)
    (hω : omegaSuperlinear ω)
    (hY : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ZeroCurvature q A p := by
  obtain ⟨d,hq,hA⟩ := degreeBound q A
  obtain ⟨m,p₀,h0,he⟩ := precision Y.det hdet Y hω hY d
  refine ⟨p₀, fun p hp hp' => ?_⟩
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨hm,hi⟩ := he p hp hp'
  exact full_rank q A Y hq hA hsol hi h0 hm

theorem singular_curvature_of_one_solution
    (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X]) (Y : Matrix (Fin r) κ ℚ⟦X⟧)
    (i : Fin r) (j : κ) (hne : Y i j ≠ 0)
    (hsol : ∀ i j, expand q * PowerSeries.derivative (Y i j) =
      ∑ l, expand (A i l) * Y l j)
    (hω : omegaSuperlinear ω)
    (hY : ∀ i j, omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∀ k, (p : ℤ) ∣ (higher q A p).det.coeff k := by
  obtain ⟨d,hq,hA⟩ := degreeBound q A
  obtain ⟨m,p₀,h0,he⟩ := precision (Y i j) hne Y hω hY (d*r)
  refine ⟨p₀, fun p hp hp' => ?_⟩
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨hm,hi⟩ := he p hp hp'
  refine one_column q A Y ?_ hsol hi i j h0 hm
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, p*d := Finset.sum_le_sum fun i _ => natDegree_higher_le hq hA p (σ i) i
    _ = p * (d * r) := by simp [mul_comm, mul_assoc, mul_left_comm]

end PCurvatureLinearODE.Transfer

#print axioms PCurvatureLinearODE.Transfer.zero_curvature_of_fundamental_matrix
#print axioms PCurvatureLinearODE.Transfer.singular_curvature_of_one_solution
