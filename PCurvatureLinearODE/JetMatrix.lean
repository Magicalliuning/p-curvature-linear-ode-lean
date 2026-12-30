/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Jets
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Finite-precision elimination for systems, including the single-column
case. The entries are power series. No determinant is assumed to be a
unit in the power series ring. -/

open PowerSeries Matrix
namespace PCurvatureLinearODE.Jets
noncomputable section

variable {p : ℕ} [Fact p.Prime] {N m : ℕ}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def integralJets (p : ℕ) [Fact p.Prime] (N : ℕ) : Subring ℚ⟦X⟧ where
  carrier := {f | Bounded p N f}
  add_mem' := by
    intro f g hf hg k hk
    rw [map_add]
    exact padicNorm.nonarchimedean.trans (max_le (hf k hk) (hg k hk))
  zero_mem' := by intro k hk; simp [padicNorm.zero]
  neg_mem' := by
    intro f hf k hk
    rw [map_neg, padicNorm.neg]
    exact hf k hk
  mul_mem' := fun hf hg => Bounded.mul hf hg
  one_mem' := by
    intro k hk
    rw [coeff_one]
    split <;> simp [padicNorm.zero, padicNorm.one]

lemma minors {M : Matrix ι ι ℚ⟦X⟧} (hM : ∀ i j, Bounded p N (M i j)) :
    Bounded p N M.det ∧ ∀ i j, Bounded p N (M.adjugate i j) := by
  let S := integralJets p N
  let B : Matrix ι ι S := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have he : S.subtype.mapMatrix B = M := rfl
  rw [← he, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨B.det.property, fun i j => (B.adjugate i j).property⟩

lemma sum_small {F : ι → ℚ⟦X⟧} (h : ∀ i, Small p N (F i)) :
    Small p N (∑ i, F i) := by
  intro k hk
  rw [map_sum]
  exact padicNorm.sum_lt' (fun i _ => h i k hk) zero_lt_one

/-- Full rank: small H Y forces small H, losing exactly the initial order
of det Y. -/
theorem right_cancel {H Y : Matrix ι ι ℚ⟦X⟧}
    (h : ∀ i j, Small p (N+m) ((H * Y) i j))
    (hY : ∀ i j, Bounded p (N+m) (Y i j))
    (h0 : ∀ j < m, coeff j Y.det = 0) (hm : padicNorm p (coeff m Y.det) = 1) :
    ∀ i j, Small p N (H i j) := by
  obtain ⟨hd, ha⟩ := minors hY
  intro i j
  refine cancel (g := Y.det) ?_ hd h0 hm
  have he : ((H * Y) * Y.adjugate) i j = H i j * Y.det := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [← he, Matrix.mul_apply]
  refine sum_small fun a => ?_
  rw [mul_comm]
  exact (ha a j).mul_small (h i a)

/-- A single nonzero column yields an obstruction on det H, without
assuming a fundamental matrix. -/
theorem single_column {H : Matrix ι ι ℚ⟦X⟧} {Y : Matrix ι κ ℚ⟦X⟧}
    (h : ∀ i j, Small p (N+m) ((H * Y) i j))
    (hH : ∀ i j, Bounded p (N+m) (H i j)) (i : ι) (j : κ)
    (hY : Bounded p (N+m) (Y i j))
    (h0 : ∀ k < m, coeff k (Y i j) = 0) (hm : padicNorm p (coeff m (Y i j)) = 1) :
    Small p N H.det := by
  refine cancel (g := Y i j) ?_ hY h0 hm
  have he : (H.adjugate * (H * Y)) i j = H.det * Y i j := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
  rw [← he, Matrix.mul_apply]
  exact sum_small fun a => ((minors hH).2 i a).mul_small (h a j)

end
end PCurvatureLinearODE.Jets

#print axioms PCurvatureLinearODE.Jets.right_cancel
#print axioms PCurvatureLinearODE.Jets.single_column
