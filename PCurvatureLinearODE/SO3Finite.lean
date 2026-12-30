/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Elementary homomorphism `U(2) → SO(3)` via Pauli matrices and the pole-orbit
counting classification of finite non-abelian subgroups of `SO(3)`:
for any two non-commuting elements `g₀, g∞` generating a finite subgroup of `SO(3)`,
either two of `{g₀, g∞, g₀⁻¹ * g∞}` have order 2 (dihedral case),
or every element of the subgroup has order at most 5 (Platonic case).
-/
noncomputable section
namespace D02SO3
open Matrix Complex

/-! ### Part 1: Explicit `U(2) → SO(3)` via Pauli matrices -/

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -I; I, 0]
  | 2 => !![1, 0; 0, -1]

def toSO3 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 / 2 : ℝ) * ((pauli i * (U * pauli j * U.conjTranspose)).trace).re

private lemma pauli_herm (i : Fin 3) : (pauli i).conjTranspose = pauli i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli, conjTranspose]

private lemma pauli_trace (i : Fin 3) : (pauli i).trace = 0 := by
  fin_cases i <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]

private lemma pauli_mul_trace (i j : Fin 3) :
    (pauli i * pauli j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma herm_trace_zero_decomp (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : X.conjTranspose = X) (hT : X.trace = 0) :
    X = ∑ i : Fin 3, (((1 / 2 : ℝ) * ((pauli i * X).trace).re : ℝ) : ℂ) • pauli i := by
  have h00 : (X 0 0).im = 0 := by
    have h := congrFun₂ hH 0 0
    simp only [conjTranspose_apply, star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  have h11 : X 1 1 = -X 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hT
    linear_combination hT
  have h10 : X 1 0 = starRingEnd ℂ (X 0 1) := by
    have h := congrFun₂ hH 1 0
    simpa only [conjTranspose_apply, star_def] using h.symm
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pauli, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h11, h10] <;>
    apply Complex.ext <;> simp [h00, h11, h10] <;> ring

private lemma conj_herm {U X : Matrix (Fin 2) (Fin 2) ℂ} (hH : X.conjTranspose = X) :
    (U * X * U.conjTranspose).conjTranspose = U * X * U.conjTranspose := by
  simp [conjTranspose_mul, hH, Matrix.mul_assoc]

private lemma conj_trace_zero {U X : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) (hT : X.trace = 0) :
    (U * X * U.conjTranspose).trace = 0 := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, hT]

private lemma unitary_mul_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) : U * U.conjTranspose = 1 :=
  mul_eq_one_comm.mp hU

private lemma pauli_lincomb (a b c : ℝ) :
    (a : ℂ) • pauli 0 + (b : ℂ) • pauli 1 + (c : ℂ) • pauli 2 =
      !![(c : ℂ), (a : ℂ) - (b : ℂ) * I; (a : ℂ) + (b : ℂ) * I, -(c : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

lemma toSO3_one : toSO3 1 = 1 := by
  ext i j
  simp only [toSO3, Matrix.of_apply, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
    pauli_mul_trace, Matrix.one_apply]
  split_ifs <;> norm_num

lemma toSO3_mul {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1) :
    toSO3 (U * V) = toSO3 U * toSO3 V := by
  ext i j
  have hVj : V * pauli j * V.conjTranspose =
      ∑ k : Fin 3, ((toSO3 V k j : ℝ) : ℂ) • pauli k :=
    herm_trace_zero_decomp _ (conj_herm (pauli_herm j)) (conj_trace_zero hV (pauli_trace j))
  have hconj : U * V * pauli j * (U * V).conjTranspose =
      U * (V * pauli j * V.conjTranspose) * U.conjTranspose := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [toSO3, Matrix.of_apply, hconj, hVj]
  simp only [Fin.sum_univ_three, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_apply, toSO3, Matrix.of_apply]
  ring

lemma toSO3_orth {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.conjTranspose * U = 1) :
    (toSO3 U)ᵀ * toSO3 U = 1 := by
  have hU' := unitary_mul_conjTranspose hU
  have hU'' : (U.conjTranspose).conjTranspose * U.conjTranspose = 1 := by
    rw [conjTranspose_conjTranspose]; exact hU'
  have hct : (toSO3 U)ᵀ = toSO3 U.conjTranspose := by
    ext i j
    simp only [transpose_apply, toSO3, Matrix.of_apply, conjTranspose_conjTranspose]
    have htr : (pauli j * (U * pauli i * U.conjTranspose)).trace =
        (pauli i * (U.conjTranspose * pauli j * U)).trace := by
      calc (pauli j * (U * pauli i * U.conjTranspose)).trace
          = ((pauli j * U) * (pauli i * U.conjTranspose)).trace := by simp [Matrix.mul_assoc]
        _ = ((pauli i * U.conjTranspose) * (pauli j * U)).trace := Matrix.trace_mul_comm _ _
        _ = (pauli i * (U.conjTranspose * pauli j * U)).trace := by simp [Matrix.mul_assoc]
    rw [htr]
  rw [hct, ← toSO3_mul hU'' hU, hU, toSO3_one]

lemma toSO3_det {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.conjTranspose * U = 1) :
    (toSO3 U).det = 1 := by
  have hX (j : Fin 3) : U * pauli j * U.conjTranspose =
      !![(toSO3 U 2 j : ℂ), (toSO3 U 0 j : ℂ) - (toSO3 U 1 j : ℂ) * I;
         (toSO3 U 0 j : ℂ) + (toSO3 U 1 j : ℂ) * I, -(toSO3 U 2 j : ℂ)] := by
    have h := herm_trace_zero_decomp _ (conj_herm (pauli_herm j)) (conj_trace_zero hU (pauli_trace j))
    change U * pauli j * U.conjTranspose = ∑ i : Fin 3, ((toSO3 U i j : ℝ) : ℂ) • pauli i at h
    rw [h, Fin.sum_univ_three, pauli_lincomb]
  have htr : ((U * pauli 0 * U.conjTranspose) * (U * pauli 1 * U.conjTranspose) *
      (U * pauli 2 * U.conjTranspose)).trace = (pauli 0 * pauli 1 * pauli 2).trace := by
    have h1 : (U * pauli 0 * U.conjTranspose) * (U * pauli 1 * U.conjTranspose) *
        (U * pauli 2 * U.conjTranspose) = U * (pauli 0 * pauli 1 * pauli 2) * U.conjTranspose := by
      calc (U * pauli 0 * U.conjTranspose) * (U * pauli 1 * U.conjTranspose) *
            (U * pauli 2 * U.conjTranspose)
          = U * pauli 0 * (U.conjTranspose * U) * pauli 1 * (U.conjTranspose * U) *
              pauli 2 * U.conjTranspose := by simp [Matrix.mul_assoc]
        _ = U * (pauli 0 * pauli 1 * pauli 2) * U.conjTranspose := by
            rw [hU]; simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  have hrhs : (pauli 0 * pauli 1 * pauli 2).trace = 2 * I := by
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hX 0, hX 1, hX 2, hrhs] at htr
  have hIm := congrArg Complex.im htr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at hIm
  rw [Matrix.det_fin_three]
  linarith

private lemma fin3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma toSO3_eq_one_iff {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.conjTranspose * U = 1) :
    toSO3 U = 1 ↔ ∃ c : ℂ, U = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · intro h1
    have hcomm (j : Fin 3) : U * pauli j = pauli j * U := by
      have hX := herm_trace_zero_decomp _ (conj_herm (pauli_herm j)) (conj_trace_zero hU (pauli_trace j))
      change U * pauli j * U.conjTranspose = ∑ i : Fin 3, ((toSO3 U i j : ℝ) : ℂ) • pauli i at hX
      rw [h1] at hX
      have hsum : ∑ i : Fin 3, (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ) • pauli i = pauli j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hsum] at hX
      calc U * pauli j = U * pauli j * (U.conjTranspose * U) := by rw [hU, Matrix.mul_one]
        _ = (U * pauli j * U.conjTranspose) * U := by simp [Matrix.mul_assoc]
        _ = pauli j * U := by rw [hX]
    have hc2 := congrFun₂ (hcomm 2) 0 1
    have hc2' := congrFun₂ (hcomm 2) 1 0
    have hc0 := congrFun₂ (hcomm 0) 0 1
    simp only [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc2 hc2' hc0
    have h01 : U 0 1 = 0 := by linear_combination -hc2 / 2
    have h10 : U 1 0 = 0 := by linear_combination hc2' / 2
    have hdiag : U 0 0 = U 1 1 := by linear_combination hc0
    refine ⟨U 0 0, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [h01, h10, hdiag]
  · rintro ⟨c, rfl⟩
    have hcc : c * starRingEnd ℂ c = 1 := by
      have h := congrFun₂ hU 0 0
      simpa [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_def] using h
    have hc : starRingEnd ℂ c * c = 1 := by rw [mul_comm]; exact hcc
    ext i j
    simp only [toSO3, Matrix.of_apply, conjTranspose_smul, conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, star_def,
      hc, hcc, one_smul, pauli_mul_trace, Matrix.one_apply]
    split_ifs <;> norm_num

/-! ### Part 2: Elementary `SO(3)` Axis and Pole-Orbit Classification -/

def IsSO3 (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  gᵀ * g = 1 ∧ g.det = 1

def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, u i * v i

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

def mat3 (u v w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match i with | 0 => u j | 1 => v j | 2 => w j

lemma dot3_mulVec {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) (u v : Fin 3 → ℝ) :
    dot3 (g *ᵥ u) (g *ᵥ v) = dot3 u v := by
  change (g *ᵥ u) ⬝ᵥ (g *ᵥ v) = u ⬝ᵥ v
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, mulVec_mulVec, hg, one_mulVec]

lemma cross3_orthogonal {u v : Fin 3 → ℝ} :
    dot3 u (cross3 u v) = 0 ∧ dot3 v (cross3 u v) = 0 := by
  constructor <;> (simp only [dot3, cross3, Fin.sum_univ_three]; ring)

lemma cross3_norm_sq (u v : Fin 3 → ℝ) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - (dot3 u v) ^ 2 := by
  simp only [dot3, cross3, Fin.sum_univ_three]
  ring

lemma det_cols_eq_dot_cross (u v w : Fin 3 → ℝ) :
    (mat3 u v w).det = dot3 (cross3 u v) w := by
  rw [Matrix.det_fin_three]
  simp only [mat3, dot3, cross3, Fin.sum_univ_three, Matrix.of_apply]
  ring

lemma cross3_eq_zero_iff {u v : Fin 3 → ℝ} (hu : dot3 u u = 1) (hv : dot3 v v = 1) :
    cross3 u v = 0 ↔ v = u ∨ v = -u := by
  constructor
  · intro h0
    have hsq := cross3_norm_sq u v
    rw [h0, hu, hv] at hsq
    have hdot0 : dot3 (0 : Fin 3 → ℝ) 0 = 0 := by simp [dot3]
    rw [hdot0, mul_one] at hsq
    have h1 : (dot3 u v - 1) * (dot3 u v + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · left
      have hdiff : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 + (v 2 - u 2) ^ 2 = 0 := by
        simp only [dot3, Fin.sum_univ_three] at hu hv h; linarith
      apply fin3_ext <;>
        nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1), sq_nonneg (v 2 - u 2)]
    · right
      have hsum : (v 0 + u 0) ^ 2 + (v 1 + u 1) ^ 2 + (v 2 + u 2) ^ 2 = 0 := by
        simp only [dot3, Fin.sum_univ_three] at hu hv h; linarith
      apply fin3_ext <;>
        (simp only [Pi.neg_apply]; nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1), sq_nonneg (v 2 + u 2)])
  · rintro (rfl | rfl) <;>
      (ext i; fin_cases i <;> simp [cross3] <;> ring)

lemma mulVec_cross3 {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSO3 g) (u v : Fin 3 → ℝ) :
    g *ᵥ cross3 u v = cross3 (g *ᵥ u) (g *ᵥ v) := by
  have hdet (w : Fin 3 → ℝ) : dot3 (cross3 (g *ᵥ u) (g *ᵥ v)) (g *ᵥ w) = dot3 (cross3 u v) w := by
    rw [← det_cols_eq_dot_cross, ← det_cols_eq_dot_cross]
    have hmat : mat3 (g *ᵥ u) (g *ᵥ v) (g *ᵥ w) = mat3 u v w * gᵀ := by
      ext i j
      fin_cases i <;>
        (simp [mat3, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, hg.2, mul_one]
  have hgg' : g * gᵀ = 1 := mul_eq_one_comm.mp hg.1
  have he (i : Fin 3) :
      dot3 (g *ᵥ cross3 u v) (Pi.single i 1) = dot3 (cross3 (g *ᵥ u) (g *ᵥ v)) (Pi.single i 1) := by
    let e : Fin 3 → ℝ := Pi.single i 1
    have h1 : g *ᵥ (gᵀ *ᵥ e) = e := by rw [mulVec_mulVec, hgg', one_mulVec]
    calc dot3 (g *ᵥ cross3 u v) e
        = dot3 (g *ᵥ cross3 u v) (g *ᵥ (gᵀ *ᵥ e)) := by rw [h1]
      _ = dot3 (cross3 u v) (gᵀ *ᵥ e) := dot3_mulVec hg.1 _ _
      _ = dot3 (cross3 (g *ᵥ u) (g *ᵥ v)) (g *ᵥ (gᵀ *ᵥ e)) := (hdet _).symm
      _ = dot3 (cross3 (g *ᵥ u) (g *ᵥ v)) e := by rw [h1]
  ext i
  have hi := he i
  fin_cases i <;> simpa [dot3, Fin.sum_univ_three] using hi

private lemma exists_mulVec_eq_zero_of_det_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det = 0) :
    ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  have hdet_eq : dot3 (cross3 (M 0) (M 1)) (M 2) = 0 := by
    have hM : M = mat3 (M 0) (M 1) (M 2) := by
      ext i j; fin_cases i <;> rfl
    rw [hM, det_cols_eq_dot_cross] at hdet
    exact hdet
  by_cases h01 : cross3 (M 0) (M 1) ≠ 0
  · refine ⟨cross3 (M 0) (M 1), h01, ?_⟩
    apply fin3_ext
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 0) (v := M 1)).1
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 0) (v := M 1)).2
    · simp only [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three, Pi.zero_apply] at hdet_eq ⊢; linarith
  push_neg at h01
  by_cases h02 : cross3 (M 0) (M 2) ≠ 0
  · refine ⟨cross3 (M 0) (M 2), h02, ?_⟩
    apply fin3_ext
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 0) (v := M 2)).1
    · simp only [Matrix.mulVec, dotProduct, dot3, cross3, Fin.sum_univ_three, Pi.zero_apply] at hdet_eq ⊢; linarith
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 0) (v := M 2)).2
  push_neg at h02
  by_cases h12 : cross3 (M 1) (M 2) ≠ 0
  · refine ⟨cross3 (M 1) (M 2), h12, ?_⟩
    apply fin3_ext
    · simp only [Matrix.mulVec, dotProduct, dot3, cross3, Fin.sum_univ_three, Pi.zero_apply] at hdet_eq ⊢; linarith
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 1) (v := M 2)).1
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using (cross3_orthogonal (u := M 1) (v := M 2)).2
  push_neg at h12
  -- All three row cross products are zero!
  have hbc (r s u : Fin 3 → ℝ) (hcr : cross3 r s = 0) (hr : dot3 r r ≠ 0) (hu : dot3 r u = 0) :
      dot3 s u = 0 := by
    have h0 := congrFun hcr 0; have h1 := congrFun hcr 1; have h2 := congrFun hcr 2
    simp only [cross3, Pi.zero_apply] at h0 h1 h2
    have hid : dot3 r r * dot3 s u - dot3 r s * dot3 r u =
        (r 1 * s 2 - r 2 * s 1) * (r 1 * u 2 - r 2 * u 1) +
        (r 2 * s 0 - r 0 * s 2) * (r 2 * u 0 - r 0 * u 2) +
        (r 0 * s 1 - r 1 * s 0) * (r 0 * u 1 - r 1 * u 0) := by
      simp only [dot3, Fin.sum_univ_three]; ring
    rw [h0, h1, h2, hu] at hid
    have hmul : dot3 r r * dot3 s u = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hr
  have hex_orth (r : Fin 3 → ℝ) : ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ dot3 r u = 0 := by
    by_cases h0 : r 0 = 0
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · intro e; have := congrFun e 0; simp at this
      · simp [dot3, Fin.sum_univ_three, h0]
    · refine ⟨fun i => match i with | 0 => -r 1 | 1 => r 0 | 2 => 0, ?_, ?_⟩
      · intro e; exact h0 (by simpa using congrFun e 1)
      · simp [dot3, Fin.sum_univ_three]; ring
  have hnorm_ne (r : Fin 3 → ℝ) (hr : r ≠ 0) : dot3 r r ≠ 0 := by
    intro he; apply hr; apply fin3_ext <;>
      (simp only [dot3, Fin.sum_univ_three, Pi.zero_apply] at he ⊢;
       nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)])
  have hsym (a b : Fin 3 → ℝ) (h : cross3 a b = 0) : cross3 b a = 0 := by
    ext i; have hi := congrFun h i; fin_cases i <;> simp [cross3] at hi ⊢ <;> linarith
  by_cases hr0 : M 0 ≠ 0
  · obtain ⟨u, hu0, hu⟩ := hex_orth (M 0)
    refine ⟨u, hu0, ?_⟩
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hu
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hbc _ _ _ h01 (hnorm_ne _ hr0) hu
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hbc _ _ _ h02 (hnorm_ne _ hr0) hu
  push_neg at hr0
  by_cases hr1 : M 1 ≠ 0
  · obtain ⟨u, hu0, hu⟩ := hex_orth (M 1)
    refine ⟨u, hu0, ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr0]
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hu
    · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hbc _ _ _ h12 (hnorm_ne _ hr1) hu
  push_neg at hr1
  obtain ⟨u, hu0, hu⟩ := hex_orth (M 2)
  refine ⟨u, hu0, ?_⟩
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr0]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr1]
  · simpa [Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three] using hu

lemma exists_unit_axis {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSO3 g) :
    ∃ v : Fin 3 → ℝ, dot3 v v = 1 ∧ g *ᵥ v = v := by
  have hdet0 : (g - 1).det = 0 := by
    have h1 : (g - 1).det = -(g - 1).det := by
      calc (g - 1).det = (g * (1 - gᵀ)).det := by
            rw [Matrix.mul_sub, Matrix.mul_one, mul_eq_one_comm.mp hg.1]
        _ = g.det * (1 - gᵀ).det := Matrix.det_mul _ _
        _ = ((1 - g)ᵀ).det := by rw [hg.2, one_mul, Matrix.transpose_sub, Matrix.transpose_one]
        _ = (1 - g).det := Matrix.det_transpose _
        _ = (-(g - 1)).det := by congr 1; abel
        _ = (-1 : ℝ) ^ 3 * (g - 1).det := by rw [Matrix.det_neg]; simp
        _ = -(g - 1).det := by ring
    linarith
  obtain ⟨u, hu0, hgu⟩ := exists_mulVec_eq_zero_of_det_zero (g - 1) hdet0
  have hpos : 0 < dot3 u u := by
    have hnn : 0 ≤ dot3 u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    refine lt_of_le_of_ne hnn fun he => hu0 ?_
    ext i; fin_cases i <;>
      (simp only [dot3, Fin.sum_univ_three] at he; simp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  let s := Real.sqrt (dot3 u u)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨s⁻¹ • u, ?_, ?_⟩
  · have hsq : s ^ 2 = dot3 u u := Real.sq_sqrt hpos.le
    simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hsq ⊢
    field_simp [hs0]
    linarith
  · rw [mulVec_smul]
    congr 1
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hgu
    exact hgu

lemma eq_one_of_fixes_two {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSO3 g)
    {u v : Fin 3 → ℝ} (hu : dot3 u u = 1) (hv : dot3 v v = 1)
    (hgu : g *ᵥ u = u) (hgv : g *ᵥ v = v) (hne : v ≠ u) (hne' : v ≠ -u) : g = 1 := by
  have hc0 : cross3 u v ≠ 0 := fun e => by
    rcases (cross3_eq_zero_iff hu hv).mp e with rfl | rfl
    · exact hne rfl
    · exact hne' rfl
  have hgc : g *ᵥ cross3 u v = cross3 u v := by
    rw [mulVec_cross3 hg, hgu, hgv]
  let M : Matrix (Fin 3) (Fin 3) ℝ := mat3 u v (cross3 u v)
  have hMdet : M.det ≠ 0 := by
    rw [det_cols_eq_dot_cross]
    intro he
    apply hc0
    ext i; fin_cases i <;>
      (simp only [dot3, Fin.sum_univ_three] at he; simp; nlinarith [sq_nonneg (cross3 u v 0), sq_nonneg (cross3 u v 1), sq_nonneg (cross3 u v 2)])
  have hM_eq : M * gᵀ = M := by
    ext i j
    fin_cases i
    · have h := congrFun hgu j
      simp [M, mat3, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h ⊢; linarith
    · have h := congrFun hgv j
      simp [M, mat3, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h ⊢; linarith
    · have h := congrFun hgc j
      simp [M, mat3, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h ⊢; linarith
  have hgt : gᵀ = 1 := by
    have hinv := isUnit_iff_ne_zero.mpr hMdet
    have := congrArg (M⁻¹ * ·) hM_eq
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hinv, Matrix.one_mul] at this
  simpa using congrArg Matrix.transpose hgt

/-- Two rotations in `SO(3)` fixing the same unit vector `v` commute. -/
lemma commute_of_fix_same_axis {g h : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSO3 g) (hh : IsSO3 h)
    {v : Fin 3 → ℝ} (hv : dot3 v v = 1) (hgv : g *ᵥ v = v) (hhv : h *ᵥ v = v) :
    g * h = h * g := by
  have hex : ∃ u₀ : Fin 3 → ℝ, cross3 v u₀ ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have h0 := hnone (Pi.single 0 1)
    have h1 := hnone (Pi.single 1 1)
    have hv0 : v 0 = 0 := by
      have := congrFun h1 2; simp [cross3] at this; exact this
    have hv1 : v 1 = 0 := by
      have := congrFun h0 2; simp [cross3] at this; linarith
    have hv2 : v 2 = 0 := by
      have := congrFun h0 1; simp [cross3] at this; exact this
    simp [dot3, Fin.sum_univ_three, hv0, hv1, hv2] at hv
  obtain ⟨u₀, hu₀⟩ := hex
  let c₀ := cross3 v u₀
  have hc0_pos : 0 < dot3 c₀ c₀ := by
    have hnn : 0 ≤ dot3 c₀ c₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg (c₀ i)
    refine lt_of_le_of_ne hnn fun he => hu₀ ?_
    ext i; fin_cases i <;>
      (simp only [dot3, Fin.sum_univ_three] at he; simp; nlinarith [sq_nonneg (c₀ 0), sq_nonneg (c₀ 1), sq_nonneg (c₀ 2)])
  let s := Real.sqrt (dot3 c₀ c₀)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hc0_pos).ne'
  let u : Fin 3 → ℝ := s⁻¹ • c₀
  have hu : dot3 u u = 1 := by
    have hsq : s ^ 2 = dot3 c₀ c₀ := Real.sq_sqrt hc0_pos.le
    simp only [u, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hsq ⊢
    field_simp [hs0]; linarith
  have huv : dot3 v u = 0 := by
    have h0 := (cross3_orthogonal (u := v) (v := u₀)).1
    simp only [u, c₀, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h0 ⊢
    linear_combination s⁻¹ * h0
  let w : Fin 3 → ℝ := cross3 v u
  have hw : dot3 w w = 1 := by rw [cross3_norm_sq, hv, hu, huv]; ring
  have hvw : dot3 v w = 0 := (cross3_orthogonal (u := v) (v := u)).1
  have huw : dot3 u w = 0 := (cross3_orthogonal (u := v) (v := u)).2
  have hcross_vw : cross3 v w = -u := by
    apply fin3_ext
    · simp only [w, cross3, dot3, Fin.sum_univ_three, Pi.neg_apply] at hv huv ⊢
      linear_combination v 0 * huv - u 0 * hv
    · simp only [w, cross3, dot3, Fin.sum_univ_three, Pi.neg_apply] at hv huv ⊢
      linear_combination v 1 * huv - u 1 * hv
    · simp only [w, cross3, dot3, Fin.sum_univ_three, Pi.neg_apply] at hv huv ⊢
      linear_combination v 2 * huv - u 2 * hv
  have hexp (x : Fin 3 → ℝ) : x = dot3 x v • v + dot3 x u • u + dot3 x w • w := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := mat3 v u w
    have hB : B * Bᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [B, mat3, Matrix.mul_apply, dot3, Fin.sum_univ_three] at hv hu hw huv hvw huw ⊢; linarith)
    have hBt : Bᵀ * B = 1 := mul_eq_one_comm.mp hB
    have hBx : Bᵀ *ᵥ (B *ᵥ x) = x := by rw [mulVec_mulVec, hBt, one_mulVec]
    conv_lhs => rw [← hBx]
    apply fin3_ext <;>
      (simp [B, mat3, Matrix.mulVec, dotProduct, dot3, Fin.sum_univ_three]; ring)
  have hact : ∀ (k : Matrix (Fin 3) (Fin 3) ℝ), IsSO3 k → k *ᵥ v = v →
      ∃ a b : ℝ, k *ᵥ u = a • u + b • w ∧ k *ᵥ w = (-b) • u + a • w := by
    intro k hk hkv
    let a := dot3 (k *ᵥ u) u
    let b := dot3 (k *ᵥ u) w
    have hkv_u : dot3 (k *ᵥ u) v = 0 := by
      calc dot3 (k *ᵥ u) v = dot3 (k *ᵥ u) (k *ᵥ v) := by rw [hkv]
        _ = dot3 u v := dot3_mulVec hk.1 _ _
        _ = 0 := by simp only [dot3, Fin.sum_univ_three] at huv ⊢; linarith
    have hku : k *ᵥ u = a • u + b • w := by
      have hx := hexp (k *ᵥ u)
      rw [hkv_u, zero_smul, zero_add] at hx
      exact hx
    have hkw : k *ᵥ w = (-b) • u + a • w := by
      calc k *ᵥ w = k *ᵥ cross3 v u := rfl
        _ = cross3 (k *ᵥ v) (k *ᵥ u) := mulVec_cross3 hk v u
        _ = cross3 v (a • u + b • w) := by rw [hkv, hku]
        _ = a • cross3 v u + b • cross3 v w := by
            ext i; fin_cases i <;> simp [cross3] <;> ring
        _ = (-b) • u + a • w := by rw [hcross_vw]; ext i; simp; ring
    exact ⟨a, b, hku, hkw⟩
  obtain ⟨a₁, b₁, hgu, hgw⟩ := hact g hg hgv
  obtain ⟨a₂, b₂, hhu, hhw⟩ := hact h hh hhv
  have hgh_v : (g * h) *ᵥ v = (h * g) *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hhv, hgv, hhv]
  have hgh_u : (g * h) *ᵥ u = (h * g) *ᵥ u := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hhu, hgu]
    simp only [mulVec_add, mulVec_smul, hgu, hgw, hhu, hhw]
    ext i; simp; ring
  have hgh_w : (g * h) *ᵥ w = (h * g) *ᵥ w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hhw, hgw]
    simp only [mulVec_add, mulVec_smul, hgu, hgw, hhu, hhw]
    ext i; simp; ring
  have hmul : ∀ x, (g * h) *ᵥ x = (h * g) *ᵥ x := fun x => by
    rw [hexp x]
    simp only [mulVec_add, mulVec_smul, hgh_v, hgh_u, hgh_w]
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (hmul (Pi.single j 1)) i

private lemma platonic_stabilizer_le_five (a b c x y z N : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : ¬(a = 2 ∧ b = 2)) (hac : ¬(a = 2 ∧ c = 2)) (hbc : ¬(b = 2 ∧ c = 2))
    (hxa : x * a = N) (hyb : y * b = N) (hzc : z * c = N) (hxyz : x + y + z = N + 2) :
    a ≤ 5 ∧ b ≤ 5 ∧ c ≤ 5 := by
  have hsome2 : a = 2 ∨ b = 2 ∨ c = 2 := by
    by_contra hno
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    have hc3 : 3 ≤ c := by omega
    have h1 : 3 * x ≤ N := by rw [mul_comm, ← hxa]; exact Nat.mul_le_mul_left x ha3
    have h2 : 3 * y ≤ N := by rw [mul_comm, ← hyb]; exact Nat.mul_le_mul_left y hb3
    have h3 : 3 * z ≤ N := by rw [mul_comm, ← hzc]; exact Nat.mul_le_mul_left z hc3
    omega
  have hsym : ∀ q r u v w : ℕ, 3 ≤ q → 3 ≤ r →
      u * 2 = N → v * q = N → w * r = N → u + v + w = N + 2 → q ≤ 5 ∧ r ≤ 5 := by
    intro q r u v w hq hr hu hv hw huvw
    have hsome3 : q = 3 ∨ r = 3 := by
      by_contra hno
      have hq4 : 4 ≤ q := by omega
      have hr4 : 4 ≤ r := by omega
      have h4v : 4 * v ≤ N := by rw [mul_comm, ← hv]; exact Nat.mul_le_mul_left v hq4
      have h4w : 4 * w ≤ N := by rw [mul_comm, ← hw]; exact Nat.mul_le_mul_left w hr4
      omega
    rcases hsome3 with rfl | rfl
    · have h6w : 6 * w = N + 12 := by omega
      refine ⟨by omega, ?_⟩
      by_contra hr6
      have h6le : 6 * w ≤ N := by rw [mul_comm, ← hw]; exact Nat.mul_le_mul_left w (by omega)
      omega
    · have h6v : 6 * v = N + 12 := by omega
      refine ⟨?_, by omega⟩
      by_contra hq6
      have h6le : 6 * v ≤ N := by rw [mul_comm, ← hv]; exact Nat.mul_le_mul_left v (by omega)
      omega
  rcases hsome2 with rfl | rfl | rfl
  · have h23 := hsym b c x y z (by omega) (by omega) hxa hyb hzc hxyz
    exact ⟨by omega, h23.1, h23.2⟩
  · have h23 := hsym a c y x z (by omega) (by omega) hyb hxa hzc (by omega)
    exact ⟨h23.1, by omega, h23.2⟩
  · have h23 := hsym a b z x y (by omega) (by omega) hzc hxa hyb (by omega)
    exact ⟨h23.1, h23.2, by omega⟩

set_option maxHeartbeats 800000 in
/-- Pole-orbit counting classification for finite non-abelian subgroups of `SO(3)`:
if `g₀, ginf` are non-commuting elements of a finite group `G` embedded in `SO(3)` (as a
finite set of `SO(3)` matrices closed under `1`, `*`, and `ᵀ`), then EITHER at least two of
`{g₀, ginf, g₀ᵀ * ginf}` satisfy `x ^ 2 = 1` (dihedral case), OR every element `g ∈ G` satisfies
`∃ m, 1 ≤ m ∧ m ≤ 5 ∧ g ^ m = 1` (Platonic case). -/
theorem finite_SO3_dichotomy
    (G : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ G)
    (hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G)
    (hinv : ∀ a ∈ G, aᵀ ∈ G)
    (hSO3 : ∀ a ∈ G, IsSO3 a)
    {g₀ ginf : Matrix (Fin 3) (Fin 3) ℝ}
    (hg₀ : g₀ ∈ G) (hginf : ginf ∈ G)
    (hnc : g₀ * ginf ≠ ginf * g₀) :
    (g₀ ^ 2 = 1 ∧ ginf ^ 2 = 1) ∨
    (g₀ ^ 2 = 1 ∧ (g₀ᵀ * ginf) ^ 2 = 1) ∨
    (ginf ^ 2 = 1 ∧ (g₀ᵀ * ginf) ^ 2 = 1) ∨
    (∀ g ∈ G, ∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ g ^ m = 1) := by
  classical
  -- Step 1: Construct the finite set P of all poles of nontrivial elements of G
  let Gne := G.erase 1
  have haxis : ∀ g ∈ Gne, ∃ v : Fin 3 → ℝ, dot3 v v = 1 ∧ g *ᵥ v = v :=
    fun g hg => exists_unit_axis (hSO3 g (Finset.mem_of_mem_erase hg))
  let poleOf (g : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
    if h : g ∈ Gne then (haxis g h).choose else ![1, 0, 0]
  have hpole_unit : ∀ g ∈ Gne, dot3 (poleOf g) (poleOf g) = 1 := fun g hg => by
    simp only [poleOf, dif_pos hg]; exact (haxis g hg).choose_spec.1
  have hpole_fix : ∀ g ∈ Gne, g *ᵥ poleOf g = poleOf g := fun g hg => by
    simp only [poleOf, dif_pos hg]; exact (haxis g hg).choose_spec.2
  let P : Finset (Fin 3 → ℝ) := Gne.image poleOf ∪ Gne.image (fun g => -poleOf g)
  have hP_unit : ∀ p ∈ P, dot3 p p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
      exact hpole_unit g hg
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
      simpa [dot3] using hpole_unit g hg
  have hP_mem_iff : ∀ p : Fin 3 → ℝ, p ∈ P ↔ dot3 p p = 1 ∧ ∃ g ∈ Gne, g *ᵥ p = p := by
    intro p
    constructor
    · intro hp
      refine ⟨hP_unit p hp, ?_⟩
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
        exact ⟨g, hg, hpole_fix g hg⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
        exact ⟨g, hg, by rw [mulVec_neg, hpole_fix g hg]⟩
    · rintro ⟨hp1, g, hg, hgp⟩
      have hne_g : g ≠ 1 := (Finset.mem_erase.mp hg).1
      have hso3 := hSO3 g (Finset.mem_of_mem_erase hg)
      by_cases h1p : p = poleOf g
      · rw [h1p]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)
      · by_cases h2p : p = -poleOf g
        · rw [h2p]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
        · exact (hne_g (eq_one_of_fixes_two hso3 (hpole_unit g hg) hp1
            (hpole_fix g hg) hgp h1p h2p)).elim
  have hG_act_P : ∀ g ∈ G, ∀ p ∈ P, g *ᵥ p ∈ P := by
    intro g hg p hp
    obtain ⟨hp1, k, hk, hkp⟩ := (hP_mem_iff p).mp hp
    rw [hP_mem_iff]
    refine ⟨by rw [dot3_mulVec (hSO3 g hg).1]; exact hp1, g * k * gᵀ, ?_, ?_⟩
    · have hkG := Finset.mem_of_mem_erase hk
      have hgkG : g * k * gᵀ ∈ G := hmul _ (hmul _ hg _ hkG) _ (hinv g hg)
      refine Finset.mem_erase.mpr ⟨?_, hgkG⟩
      intro he
      have : k = 1 := by
        have h1' := congrArg (fun M => gᵀ * M * g) he
        simp only [Matrix.mul_assoc, Matrix.mul_one, (hSO3 g hg).1] at h1'
        have hgg' : gᵀ * (g * k * gᵀ * g) = k := by
          calc gᵀ * (g * k * gᵀ * g) = (gᵀ * g) * k * (gᵀ * g) := by simp [Matrix.mul_assoc]
            _ = k := by rw [(hSO3 g hg).1]; simp
        rw [← hgg']
        simpa [Matrix.mul_assoc, (hSO3 g hg).1] using h1'
      exact (Finset.mem_erase.mp hk).1 this
    · rw [mulVec_mulVec]
      have hmulg : (g * k * gᵀ) * g = g * k := by
        simp only [Matrix.mul_assoc, (hSO3 g hg).1, Matrix.mul_one]
      rw [hmulg, ← mulVec_mulVec, hkp]
  -- Step 2: Double counting of {(g, p) ∈ Gne × P | g *ᵥ p = p}
  have hfixed_card : ∀ g ∈ Gne, (P.filter fun p => g *ᵥ p = p).card = 2 := by
    intro g hg
    have hv := hpole_unit g hg
    have hneq : poleOf g ≠ -poleOf g := by
      intro e
      have h0 : poleOf g = 0 := by
        apply fin3_ext
        · have := congrFun e 0; simp only [Pi.neg_apply] at this; simp only [Pi.zero_apply]; linarith
        · have := congrFun e 1; simp only [Pi.neg_apply] at this; simp only [Pi.zero_apply]; linarith
        · have := congrFun e 2; simp only [Pi.neg_apply] at this; simp only [Pi.zero_apply]; linarith
      rw [h0] at hv; simp [dot3] at hv
    have hset : P.filter (fun p => g *ᵥ p = p) = {poleOf g, -poleOf g} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hgp⟩
        by_contra h
        push_neg at h
        exact (Finset.mem_erase.mp hg).1
          (eq_one_of_fixes_two (hSO3 g (Finset.mem_of_mem_erase hg)) hv (hP_unit p hp)
            (hpole_fix g hg) hgp h.1 h.2)
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg), hpole_fix g hg⟩
        · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg),
            by rw [mulVec_neg, hpole_fix g hg]⟩
    rw [hset, Finset.card_pair hneq]
  -- Stabilizer and orbit of p ∈ P
  let stab (p : Fin 3 → ℝ) : Finset (Matrix (Fin 3) (Fin 3) ℝ) := G.filter fun g => g *ᵥ p = p
  let orb (p : Fin 3 → ℝ) : Finset (Fin 3 → ℝ) := G.image fun g => g *ᵥ p
  have hstab_ne_one (p : Fin 3 → ℝ) : (Gne.filter fun g => g *ᵥ p = p).card + 1 = (stab p).card := by
    have h1s : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ stab p :=
      Finset.mem_filter.mpr ⟨h1, one_mulVec p⟩
    have heq : Gne.filter (fun g => g *ᵥ p = p) = (stab p).erase 1 := by
      ext g; simp only [Gne, stab, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_add_one h1s]
  have horb_stab (p : Fin 3 → ℝ) (hp : p ∈ P) : (orb p).card * (stab p).card = G.card := by
    have hfiber : ∀ q ∈ orb p, (G.filter fun g => g *ᵥ p = q).card = (stab p).card := by
      intro q hq
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.card_bij (fun g _ => hᵀ * g) ?_ ?_ ?_
      · intro g hg
        obtain ⟨hgG, hgp⟩ := Finset.mem_filter.mp hg
        refine Finset.mem_filter.mpr ⟨hmul _ (hinv h hh) _ hgG, ?_⟩
        rw [← mulVec_mulVec, hgp, mulVec_mulVec, (hSO3 h hh).1, one_mulVec]
      · intro g₁ hg₁ g₂ hg₂ he
        have := congrArg (h * ·) he
        simp only [← Matrix.mul_assoc, mul_eq_one_comm.mp (hSO3 h hh).1, Matrix.one_mul] at this
        exact this
      · intro k hk
        obtain ⟨hkG, hkp⟩ := Finset.mem_filter.mp hk
        refine ⟨h * k, Finset.mem_filter.mpr ⟨hmul _ hh _ hkG, ?_⟩, ?_⟩
        · rw [← mulVec_mulVec, hkp]
        · rw [← Matrix.mul_assoc, (hSO3 h hh).1, Matrix.one_mul]
    calc (orb p).card * (stab p).card
        = ∑ q ∈ orb p, (stab p).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ q ∈ orb p, (G.filter fun g => g *ᵥ p = q).card :=
          Finset.sum_congr rfl fun q hq => (hfiber q hq).symm
      _ = G.card := (Finset.card_eq_sum_card_image (fun g => g *ᵥ p) G).symm
  -- Partition P into distinct orbits O ∈ Orbs := P.image orb
  let Orbs : Finset (Finset (Fin 3 → ℝ)) := P.image orb
  have horb_sub : ∀ p ∈ P, orb p ⊆ P := by
    intro p hp q hq
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    exact hG_act_P g hg p hp
  have horb_eq_of_mem : ∀ p ∈ P, ∀ q ∈ orb p, orb q = orb p := by
    intro p hp q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    ext r
    simp only [orb, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g * h, hmul _ hg _ hh, by rw [← mulVec_mulVec]⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g * hᵀ, hmul _ hg _ (hinv h hh), ?_⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, (hSO3 h hh).1, Matrix.mul_one]
  have hstab_eq_of_mem : ∀ p ∈ P, ∀ q ∈ orb p, (stab q).card = (stab p).card := by
    intro p hp q hq
    have hqP : q ∈ P := horb_sub p hp hq
    have ho : orb q = orb p := horb_eq_of_mem p hp q hq
    have hcard_pos : 0 < (orb p).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_image.mpr ⟨1, h1, one_mulVec p⟩⟩
    have h1 := horb_stab p hp
    have h2 := horb_stab q hqP
    rw [ho] at h2
    exact Nat.eq_of_mul_eq_mul_left hcard_pos (h2.trans h1.symm)
  have hOrbs_disj : Set.PairwiseDisjoint (Orbs : Set (Finset (Fin 3 → ℝ))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hO₂
    exact hne ((horb_eq_of_mem p₁ hp₁ q hq₁).symm.trans (horb_eq_of_mem p₂ hp₂ q hq₂))
  have hOrbs_biUnion : Orbs.biUnion id = P := by
    ext q
    simp only [Finset.mem_biUnion, id_eq, Orbs, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
      exact horb_sub p hp hq
    · intro hq
      exact ⟨orb q, ⟨q, hq, rfl⟩, Finset.mem_image.mpr ⟨1, h1, one_mulVec q⟩⟩
  -- Double counting equation: 2 * (G.card - 1) = ∑ O ∈ Orbs, (G.card - O.card)
  have hcount : 2 * (G.card - 1) = ∑ O ∈ Orbs, (G.card - O.card) := by
    have hLHS : ∑ g ∈ Gne, (P.filter fun p => g *ᵥ p = p).card = 2 * (G.card - 1) := by
      rw [Finset.sum_congr rfl hfixed_card, Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.card_erase_of_mem h1]
    have hswap : ∑ g ∈ Gne, (P.filter fun p => g *ᵥ p = p).card =
        ∑ p ∈ P, (Gne.filter fun g => g *ᵥ p = p).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hRHS : ∑ p ∈ P, (Gne.filter fun g => g *ᵥ p = p).card =
        ∑ O ∈ Orbs, (G.card - O.card) := by
      rw [← hOrbs_biUnion, Finset.sum_biUnion hOrbs_disj]
      refine Finset.sum_congr rfl fun O hO => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hO
      dsimp only [id_eq]
      have hterm : ∀ q ∈ orb p, (Gne.filter fun g => g *ᵥ q = q).card = (stab p).card - 1 := by
        intro q hq
        have h1' := hstab_ne_one q
        have h2' := hstab_eq_of_mem p hp q hq
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hmul' := horb_stab p hp
      have hsp : 1 ≤ (stab p).card := by
        have := hstab_ne_one p; omega
      rw [Nat.mul_sub_left_distrib, mul_one, hmul']
    rw [← hLHS, hswap, hRHS]
  -- Properties of every orbit O ∈ Orbs
  have hO_props : ∀ O ∈ Orbs, ∃ n : ℕ, 2 ≤ n ∧ O.card * n = G.card ∧
      ∀ p ∈ O, (stab p).card = n := by
    intro O hO
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨_, g, hg, hgp⟩ := (hP_mem_iff p).mp hp
    have hne1 : 1 ≤ (Gne.filter fun g => g *ᵥ p = p).card :=
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hgp⟩⟩
    have hn2 : 2 ≤ (stab p).card := by have := hstab_ne_one p; omega
    exact ⟨(stab p).card, hn2, horb_stab p hp, fun q hq => hstab_eq_of_mem p hp q hq⟩
  have hG_ge2 : 2 ≤ G.card := by
    have hneq : g₀ ≠ ginf := fun e => hnc (by rw [e])
    exact Finset.one_lt_card.mpr ⟨g₀, hg₀, ginf, hginf, hneq⟩
  -- Every orbit contributes at least G.card / 2, i.e., 2 * (G.card - O.card) ≥ G.card
  have hO_lb : ∀ O ∈ Orbs, G.card ≤ 2 * (G.card - O.card) := by
    intro O hO
    obtain ⟨n, hn2, hmul', _⟩ := hO_props O hO
    have hle : 2 * O.card ≤ G.card := by
      calc 2 * O.card = O.card * 2 := mul_comm _ _
        _ ≤ O.card * n := Nat.mul_le_mul_left _ hn2
        _ = G.card := hmul'
    omega
  have hOrbs_card_le3 : Orbs.card ≤ 3 := by
    by_contra h4
    push_neg at h4
    have hsum : Orbs.card * G.card ≤ ∑ O ∈ Orbs, 2 * (G.card - O.card) := by
      calc Orbs.card * G.card = ∑ _O ∈ Orbs, G.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ O ∈ Orbs, 2 * (G.card - O.card) := Finset.sum_le_sum hO_lb
    rw [← Finset.mul_sum, ← hcount] at hsum
    have h4G : 4 * G.card ≤ Orbs.card * G.card := Nat.mul_le_mul_right G.card h4
    omega
  have hOrbs_card_ge2 : 2 ≤ Orbs.card := by
    by_contra h1'
    push_neg at h1'
    have hsum : ∑ O ∈ Orbs, (G.card - O.card) ≤ Orbs.card * (G.card - 1) := by
      refine le_trans (Finset.sum_le_sum fun O hO => ?_) (by rw [Finset.sum_const, smul_eq_mul])
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hO
      have hpos : 1 ≤ (orb p).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_image.mpr ⟨1, h1, one_mulVec p⟩⟩
      omega
    rw [← hcount] at hsum
    have : Orbs.card * (G.card - 1) ≤ 1 * (G.card - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Helper: order of any g ∈ stab p divides (stab p).card, so g ^ (stab p).card = 1
  have hpow_stab : ∀ (p : Fin 3 → ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ),
      g ∈ stab p → g ^ (stab p).card = 1 := by
    intro p g hg
    -- Since G is finite, the powers of g in stab p repeat; find smallest period m ≤ (stab p).card
    have hsub_mul : ∀ a ∈ stab p, ∀ b ∈ stab p, a * b ∈ stab p := by
      intro a ha b hb
      obtain ⟨haG, hap⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbG, hbp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hmul _ haG _ hbG, by rw [← mulVec_mulVec, hbp, hap]⟩
    have hsub_inv : ∀ a ∈ stab p, aᵀ ∈ stab p := by
      intro a ha
      obtain ⟨haG, hap⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hinv a haG, ?_⟩
      calc aᵀ *ᵥ p = aᵀ *ᵥ (a *ᵥ p) := by rw [hap]
        _ = (aᵀ * a) *ᵥ p := by rw [mulVec_mulVec]
        _ = p := by rw [(hSO3 a haG).1, one_mulVec]
    -- Use finite group structure on the subtype {x // x ∈ stab p}
    let H : Subgroup (Matrix (Fin 3) (Fin 3) ℝ)ˣ := {
      carrier := {u | (u : Matrix (Fin 3) (Fin 3) ℝ) ∈ stab p}
      mul_mem' := fun ha hb => hsub_mul _ ha _ hb
      one_mem' := Finset.mem_filter.mpr ⟨h1, one_mulVec p⟩
      inv_mem' := fun {u} hu => by
        have hG := (Finset.mem_filter.mp hu).1
        have hinv_eq : ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) =
            (u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
          have h1' : (u : Matrix (Fin 3) (Fin 3) ℝ) *
              ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
            u.mul_inv
          have h2' := (hSO3 _ hG).1
          calc ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ)
              = ((u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (u : Matrix (Fin 3) (Fin 3) ℝ)) *
                  ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) := by
                    rw [h2', Matrix.one_mul]
            _ = (u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [Matrix.mul_assoc, h1', Matrix.mul_one]
        change ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) ∈ stab p
        rw [hinv_eq]
        exact hsub_inv _ hu
    }
    let toUnit (a : Matrix (Fin 3) (Fin 3) ℝ) (ha : a ∈ stab p) : H :=
      ⟨⟨a, aᵀ, mul_eq_one_comm.mp (hSO3 a (Finset.mem_filter.mp ha).1).1,
        (hSO3 a (Finset.mem_filter.mp ha).1).1⟩, ha⟩
    let eH : (stab p) ≃ H := {
      toFun := fun x => toUnit x.1 x.2
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨u, hu⟩ => by apply Subtype.ext; apply Units.ext; rfl
    }
    letI : Fintype H := Fintype.ofEquiv (stab p) eH
    have hcard_eq : Fintype.card H = (stab p).card :=
      (Fintype.card_congr eH).symm.trans (Fintype.card_coe (stab p))
    have hpow := pow_card_eq_one (x := toUnit g hg)
    rw [hcard_eq] at hpow
    have hval := congrArg (fun x : H => (x.1 : Matrix (Fin 3) (Fin 3) ℝ)) hpow
    simpa [toUnit] using hval
  -- Case split on Orbs.card ∈ {2, 3}
  have hOrbs_2_or_3 : Orbs.card = 2 ∨ Orbs.card = 3 := by omega
  rcases hOrbs_2_or_3 with h2 | h3
  · -- Case 2 orbits: contradicts non-commutativity (G must fix a single axis, hence abelian!)
    obtain ⟨O₁, O₂, hne, hOrbs_eq2⟩ := Finset.card_eq_two.mp h2
    rw [hOrbs_eq2, Finset.sum_pair hne] at hcount
    obtain ⟨n₁, hn₁, hm₁, hs₁⟩ := hO_props O₁ (by rw [hOrbs_eq2]; simp)
    obtain ⟨n₂, hn₂, hm₂, hs₂⟩ := hO_props O₂ (by rw [hOrbs_eq2]; simp)
    have hO1_pos : 1 ≤ O₁.card := by
      by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm₁; omega
    have hO2_pos : 1 ≤ O₂.card := by
      by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm₂; omega
    have hO1_eq1 : O₁.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hO1_eq1
    have hpO1 : p ∈ O₁ := by rw [hp]; simp
    have hstab_eq : stab p = G := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have := hs₁ p hpO1
      rw [this, ← hm₁, hO1_eq1, one_mul]
    have hg0_mem : g₀ ∈ stab p := by rw [hstab_eq]; exact hg₀
    have hginf_mem : ginf ∈ stab p := by rw [hstab_eq]; exact hginf
    have hg0_fix : g₀ *ᵥ p = p := (Finset.mem_filter.mp hg0_mem).2
    have hginf_fix : ginf *ᵥ p = p := (Finset.mem_filter.mp hginf_mem).2
    have hpP : p ∈ P := by
      rw [← hOrbs_biUnion, hOrbs_eq2]
      exact Finset.mem_biUnion.mpr ⟨O₁, by simp, hpO1⟩
    exact (hnc (commute_of_fix_same_axis (hSO3 g₀ hg₀) (hSO3 ginf hginf)
      (hP_unit p hpP) hg0_fix hginf_fix)).elim
  · -- Case 3 orbits: (O₁, O₂, O₃) with stabilizer orders n₁, n₂, n₃
    obtain ⟨O₁, O₂, O₃, h12, h13, h23, hOrbs_eq⟩ := Finset.card_eq_three.mp h3
    rw [hOrbs_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hcount
    obtain ⟨n₁, hn₁, hm₁, hs₁⟩ := hO_props O₁ (by rw [hOrbs_eq]; simp)
    obtain ⟨n₂, hn₂, hm₂, hs₂⟩ := hO_props O₂ (by rw [hOrbs_eq]; simp)
    obtain ⟨n₃, hn₃, hm₃, hs₃⟩ := hO_props O₃ (by rw [hOrbs_eq]; simp)
    have hsum_O : O₁.card + O₂.card + O₃.card = G.card + 2 := by
      have hle1 : O₁.card ≤ G.card := by nlinarith
      have hle2 : O₂.card ≤ G.card := by nlinarith
      have hle3 : O₃.card ≤ G.card := by nlinarith
      omega
    -- Subcase A: At least two of n₁, n₂, n₃ equal 2 (Dihedral!)
    by_cases hdih : (n₁ = 2 ∧ n₂ = 2) ∨ (n₁ = 2 ∧ n₃ = 2) ∨ (n₂ = 2 ∧ n₃ = 2)
    · -- Helper: given one orbit O_big with card = 2 and the other two orbits having stab order 2
      have handle_dih : ∀ (Ob Oa Oc : Finset (Fin 3 → ℝ)),
          Orbs = {Ob, Oa, Oc} → Ob.card = 2 →
          (∀ p ∈ Oa, (stab p).card = 2) → (∀ p ∈ Oc, (stab p).card = 2) →
          (g₀ ^ 2 = 1 ∧ ginf ^ 2 = 1) ∨
          (g₀ ^ 2 = 1 ∧ (g₀ᵀ * ginf) ^ 2 = 1) ∨
          (ginf ^ 2 = 1 ∧ (g₀ᵀ * ginf) ^ 2 = 1) := by
        intro Ob Oa Oc hEq hOb2 hOa2 hOc2
        obtain ⟨p, q, hpq, hOb_pair⟩ := Finset.card_eq_two.mp hOb2
        have hpOb : p ∈ Ob := by rw [hOb_pair]; simp
        have hpP : p ∈ P := by
          rw [← hOrbs_biUnion, hEq]; exact Finset.mem_biUnion.mpr ⟨Ob, by simp, hpOb⟩
        -- Since p ∈ Ob and Ob = orb p, every g ∈ G maps p into {p, q}
        have hOb_orb : Ob = orb p := by
          have hmem : Ob ∈ Orbs := by rw [hEq]; simp
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
          exact (horb_eq_of_mem r hr p hpOb).symm
        -- Actually q = -p? Wait: if g ∈ G \ stab p, then g *ᵥ p = q, and g *ᵥ q = p!
        -- Even cleaner: for ANY g ∈ G \ stab p, g cannot fix p (by definition) and cannot fix q
        -- (otherwise gᵀ fixes q, and g maps {p, q} bijectively to {p, q}, so g *ᵥ q = q → g *ᵥ p = p!).
        have hnot_fix_Ob : ∀ g ∈ G, g ∉ stab p → ∀ r ∈ Ob, g *ᵥ r ≠ r := by
          intro g hg hgn r hr hgr
          have hgp_mem : g *ᵥ p ∈ Ob := by
            rw [hOb_orb]; exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
          have hgp_ne : g *ᵥ p ≠ p := fun e => hgn (Finset.mem_filter.mpr ⟨hg, e⟩)
          rw [hOb_pair, Finset.mem_insert, Finset.mem_singleton] at hr hgp_mem
          have hgp_q : g *ᵥ p = q := hgp_mem.resolve_left hgp_ne
          rcases hr with rfl | hrq
          · exact hgp_ne hgr
          · rw [hrq] at hgr
            have heq : p = q := by
              calc p = (gᵀ * g) *ᵥ p := by rw [(hSO3 g hg).1, one_mulVec]
                _ = gᵀ *ᵥ (g *ᵥ p) := (mulVec_mulVec _ _ _).symm
                _ = gᵀ *ᵥ (g *ᵥ q) := by rw [hgp_q, hgr]
                _ = (gᵀ * g) *ᵥ q := mulVec_mulVec _ _ _
                _ = q := by rw [(hSO3 g hg).1, one_mulVec]
            exact hpq heq
        -- Therefore every g ∈ G \ stab p has order 2 (its pole lies in Oa or Oc!)
        have hord2 : ∀ g ∈ G, g ∉ stab p → g ^ 2 = 1 := by
          intro g hg hgn
          have hne1 : g ≠ 1 := fun e => hgn (e ▸ Finset.mem_filter.mpr ⟨h1, one_mulVec p⟩)
          have hgGne : g ∈ Gne := Finset.mem_erase.mpr ⟨hne1, hg⟩
          let v := poleOf g
          have hvP : v ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgGne)
          have hgv : g *ᵥ v = v := hpole_fix g hgGne
          rw [← hOrbs_biUnion, hEq] at hvP
          obtain ⟨O, hO, hvO⟩ := Finset.mem_biUnion.mp hvP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hO
          rcases hO with rfl | rfl | rfl
          · exact (hnot_fix_Ob g hg hgn v hvO hgv).elim
          · have h2' := hOa2 v hvO
            rw [← h2']
            exact hpow_stab v g (Finset.mem_filter.mpr ⟨hg, hgv⟩)
          · have h2' := hOc2 v hvO
            rw [← h2']
            exact hpow_stab v g (Finset.mem_filter.mpr ⟨hg, hgv⟩)
        -- Now classify g₀, ginf ∈ stab p or ∉ stab p!
        have hg1G : g₀ᵀ * ginf ∈ G := hmul _ (hinv g₀ hg₀) _ hginf
        by_cases h0s : g₀ ∈ stab p <;> by_cases his : ginf ∈ stab p
        · -- Both in stab p → they commute, contradicting hnc!
          exact (hnc (commute_of_fix_same_axis (hSO3 g₀ hg₀) (hSO3 ginf hginf) (hP_unit p hpP)
            (Finset.mem_filter.mp h0s).2 (Finset.mem_filter.mp his).2)).elim
        · -- g₀ ∈ stab p, ginf ∉ stab p → g₀ᵀ * ginf ∉ stab p!
          have h1ns : g₀ᵀ * ginf ∉ stab p := by
            intro h1s
            have h0p := (Finset.mem_filter.mp h0s).2
            have h1p := (Finset.mem_filter.mp h1s).2
            apply his
            refine Finset.mem_filter.mpr ⟨hginf, ?_⟩
            calc ginf *ᵥ p = (g₀ * g₀ᵀ) *ᵥ (ginf *ᵥ p) := by
                  rw [mul_eq_one_comm.mp (hSO3 g₀ hg₀).1, one_mulVec]
              _ = ((g₀ * g₀ᵀ) * ginf) *ᵥ p := mulVec_mulVec _ _ _
              _ = (g₀ * (g₀ᵀ * ginf)) *ᵥ p := by rw [Matrix.mul_assoc]
              _ = g₀ *ᵥ ((g₀ᵀ * ginf) *ᵥ p) := (mulVec_mulVec _ _ _).symm
              _ = p := by rw [h1p, h0p]
          exact Or.inr (Or.inr ⟨hord2 ginf hginf his, hord2 _ hg1G h1ns⟩)
        · -- g₀ ∉ stab p, ginf ∈ stab p → g₀ᵀ * ginf ∉ stab p!
          have h1ns : g₀ᵀ * ginf ∉ stab p := by
            intro h1s
            have hip := (Finset.mem_filter.mp his).2
            have h1p := (Finset.mem_filter.mp h1s).2
            apply h0s
            refine Finset.mem_filter.mpr ⟨hg₀, ?_⟩
            calc g₀ *ᵥ p = g₀ *ᵥ ((g₀ᵀ * ginf) *ᵥ p) := by rw [h1p]
              _ = (g₀ * (g₀ᵀ * ginf)) *ᵥ p := mulVec_mulVec _ _ _
              _ = ((g₀ * g₀ᵀ) * ginf) *ᵥ p := by rw [Matrix.mul_assoc]
              _ = p := by rw [mul_eq_one_comm.mp (hSO3 g₀ hg₀).1, Matrix.one_mul, hip]
          exact Or.inr (Or.inl ⟨hord2 g₀ hg₀ h0s, hord2 _ hg1G h1ns⟩)
        · -- Both g₀, ginf ∉ stab p!
          exact Or.inl ⟨hord2 g₀ hg₀ h0s, hord2 ginf hginf his⟩
      rcases hdih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hO3 : O₃.card = 2 := by omega
        have hEq' : Orbs = {O₃, O₁, O₂} := by
          rw [hOrbs_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rcases handle_dih O₃ O₁ O₂ hEq' hO3 hs₁ hs₂ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have hO2 : O₂.card = 2 := by omega
        have hEq' : Orbs = {O₂, O₁, O₃} := by
          rw [hOrbs_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rcases handle_dih O₂ O₁ O₃ hEq' hO2 hs₁ hs₃ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have hO1 : O₁.card = 2 := by omega
        rcases handle_dih O₁ O₂ O₃ hOrbs_eq hO1 hs₂ hs₃ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · -- Subcase B: Platonic!
      have hle5 : n₁ ≤ 5 ∧ n₂ ≤ 5 ∧ n₃ ≤ 5 :=
        platonic_stabilizer_le_five n₁ n₂ n₃ O₁.card O₂.card O₃.card G.card hn₁ hn₂ hn₃
          (fun h => hdih (Or.inl h)) (fun h => hdih (Or.inr (Or.inl h)))
          (fun h => hdih (Or.inr (Or.inr h))) hm₁ hm₂ hm₃ hsum_O
      -- Every g ∈ G satisfies g ^ m = 1 for some 1 ≤ m ≤ 5!
      refine Or.inr (Or.inr (Or.inr fun g hg => ?_))
      by_cases hg1 : g = 1
      · exact ⟨1, le_rfl, by decide, by rw [hg1, pow_one]⟩
      · have hgGne : g ∈ Gne := Finset.mem_erase.mpr ⟨hg1, hg⟩
        let v := poleOf g
        have hvP : v ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgGne)
        have hgv : g *ᵥ v = v := hpole_fix g hgGne
        rw [← hOrbs_biUnion, hOrbs_eq] at hvP
        obtain ⟨O, hO, hvO⟩ := Finset.mem_biUnion.mp hvP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO
        rcases hO with rfl | rfl | rfl
        · refine ⟨n₁, by omega, hle5.1, ?_⟩
          rw [← hs₁ v hvO]
          exact hpow_stab v g (Finset.mem_filter.mpr ⟨hg, hgv⟩)
        · refine ⟨n₂, by omega, hle5.2.1, ?_⟩
          rw [← hs₂ v hvO]
          exact hpow_stab v g (Finset.mem_filter.mpr ⟨hg, hgv⟩)
        · refine ⟨n₃, by omega, hle5.2.2, ?_⟩
          rw [← hs₃ v hvO]
          exact hpow_stab v g (Finset.mem_filter.mpr ⟨hg, hgv⟩)

end D02SO3
#print axioms D02SO3.toSO3_one
#print axioms D02SO3.toSO3_mul
#print axioms D02SO3.toSO3_orth
#print axioms D02SO3.toSO3_det
#print axioms D02SO3.toSO3_eq_one_iff
#print axioms D02SO3.finite_SO3_dichotomy
