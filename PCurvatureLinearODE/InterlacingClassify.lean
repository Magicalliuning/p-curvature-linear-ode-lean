/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.SO3Finite
public import PCurvatureLinearODE.Interlacing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

/-!
Levelt companion matrices, positive-definite Hermitian conjugation for
interlacing rational parameters, Vandermonde finiteness in `ℤ[ζ_D]`, and
application of `finite_SO3_dichotomy` to prove the Schwarz classification
bound for `HypergeomInterlaces D A B C`.
-/
noncomputable section
namespace D02Interlace
open Matrix Complex Polynomial D02SO3

/-! ### Part 1: Positive-Definite Hermitian Factor `ρ > 0` -/

private lemma exp_two_pi_I_sub (u v : ℝ) :
    exp (2 * Real.pi * I * u) - exp (2 * Real.pi * I * v) =
      2 * I * (Real.sin (Real.pi * (u - v)) : ℂ) * exp (Real.pi * I * (u + v)) := by
  have hsin : 2 * I * (Real.sin (Real.pi * (u - v)) : ℂ) =
      exp (((Real.pi * (u - v) : ℝ) : ℂ) * I) - exp (-(((Real.pi * (u - v) : ℝ) : ℂ) * I)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    set z : ℂ := ((Real.pi * (u - v) : ℝ) : ℂ)
    rw [show -z * I = -(z * I) by ring]
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (exp (-(z * I)) - exp (z * I)) * hI2
  rw [hsin, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> (congr 1; push_cast; ring)

private lemma exp_two_pi_I_ne_of_lt {u v : ℝ} (h0 : 0 < v - u) (h1 : v - u < 1) :
    exp (2 * Real.pi * I * u) ≠ exp (2 * Real.pi * I * v) := by
  intro he
  have hsub : exp (2 * Real.pi * I * v) - exp (2 * Real.pi * I * u) = 0 := sub_eq_zero.mpr he.symm
  rw [exp_two_pi_I_sub] at hsub
  have hsin_pos : 0 < Real.sin (Real.pi * (v - u)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (by nlinarith [Real.pi_pos])
  have hne : (2 * I : ℂ) * (Real.sin (Real.pi * (v - u)) : ℂ) * exp (Real.pi * I * (v + u)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin_pos.ne')) (Complex.exp_ne_zero _)
  exact hne hsub

private lemma rho_real_pos {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hlo : min a b < c) (hhi : c < max a b) :
    let α := exp (2 * Real.pi * I * a)
    let β := exp (2 * Real.pi * I * b)
    let γ := exp (2 * Real.pi * I * c)
    α ≠ 1 ∧ β ≠ 1 ∧ γ ≠ 1 ∧ α ≠ γ ∧ β ≠ γ ∧ α ≠ β ∧
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ^ 2 = -((α - 1) * (β - 1) / ((α - γ) * (β - γ))) * γ := by
  intro α β γ
  have h1 : (1 : ℂ) = exp (2 * Real.pi * I * (0 : ℝ)) := by simp
  have hα1 : α ≠ 1 := by rw [h1]; exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  have hβ1 : β ≠ 1 := by rw [h1]; exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  have hγ1 : γ ≠ 1 := by rw [h1]; exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  have hαγ : α ≠ γ := by
    rcases lt_or_gt_of_ne (show a ≠ c by intro e; subst e; simp at hlo hhi; linarith) with h | h
    · exact exp_two_pi_I_ne_of_lt (by linarith) (by linarith)
    · exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  have hβγ : β ≠ γ := by
    rcases lt_or_gt_of_ne (show b ≠ c by intro e; subst e; simp at hlo hhi; linarith) with h | h
    · exact exp_two_pi_I_ne_of_lt (by linarith) (by linarith)
    · exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  have hαβ : α ≠ β := by
    rcases lt_or_gt_of_ne (show a ≠ b by intro e; subst e; simp at hlo hhi; linarith) with h | h
    · exact exp_two_pi_I_ne_of_lt (by linarith) (by linarith)
    · exact (exp_two_pi_I_ne_of_lt (by linarith) (by linarith)).symm
  refine ⟨hα1, hβ1, hγ1, hαγ, hβγ, hαβ, ?_⟩
  let val : ℝ := -(Real.sin (Real.pi * a) * Real.sin (Real.pi * b)) /
    (Real.sin (Real.pi * (a - c)) * Real.sin (Real.pi * (b - c)))
  have hval_pos : 0 < val := by
    have hsa : 0 < Real.sin (Real.pi * a) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha0) (by nlinarith [Real.pi_pos])
    have hsb : 0 < Real.sin (Real.pi * b) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hb0) (by nlinarith [Real.pi_pos])
    have hnum : 0 < Real.sin (Real.pi * a) * Real.sin (Real.pi * b) := mul_pos hsa hsb
    have hden_neg : Real.sin (Real.pi * (a - c)) * Real.sin (Real.pi * (b - c)) < 0 := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
        have h1' : Real.sin (Real.pi * (a - c)) < 0 := by
          have : Real.sin (Real.pi * (c - a)) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
          rw [show Real.pi * (a - c) = -(Real.pi * (c - a)) by ring, Real.sin_neg]; linarith
        have h2' : 0 < Real.sin (Real.pi * (b - c)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
        exact mul_neg_of_neg_of_pos h1' h2'
      · rw [min_eq_right hba] at hlo; rw [max_eq_left hba] at hhi
        have h1' : 0 < Real.sin (Real.pi * (a - c)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
        have h2' : Real.sin (Real.pi * (b - c)) < 0 := by
          have : Real.sin (Real.pi * (c - b)) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
          rw [show Real.pi * (b - c) = -(Real.pi * (c - b)) by ring, Real.sin_neg]; linarith
        exact mul_neg_of_pos_of_neg h1' h2'
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hnum) hden_neg
  refine ⟨Real.sqrt val, Real.sqrt_pos.mpr hval_pos, ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt hval_pos.le]
  have eα1 : α - 1 = 2 * I * (Real.sin (Real.pi * a) : ℂ) * exp (Real.pi * I * a) := by
    have := exp_two_pi_I_sub a 0; simpa [α] using this
  have eβ1 : β - 1 = 2 * I * (Real.sin (Real.pi * b) : ℂ) * exp (Real.pi * I * b) := by
    have := exp_two_pi_I_sub b 0; simpa [β] using this
  have eαγ : α - γ = 2 * I * (Real.sin (Real.pi * (a - c)) : ℂ) * exp (Real.pi * I * (a + c)) :=
    exp_two_pi_I_sub a c
  have eβγ : β - γ = 2 * I * (Real.sin (Real.pi * (b - c)) : ℂ) * exp (Real.pi * I * (b + c)) :=
    exp_two_pi_I_sub b c
  have hden1 : (α - γ) * (β - γ) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hαγ) (sub_ne_zero.mpr hβγ)
  have hden2 : ((Real.sin (Real.pi * (a - c)) : ℂ) * Real.sin (Real.pi * (b - c))) ≠ 0 := by
    intro e
    apply hden1
    rw [eαγ, eβγ]
    linear_combination 4 * I ^ 2 * exp (Real.pi * I * (a + c)) * exp (Real.pi * I * (b + c)) * e
  have hexp_cancel : exp (Real.pi * I * a) * exp (Real.pi * I * b) * γ =
      exp (Real.pi * I * (a + c)) * exp (Real.pi * I * (b + c)) := by
    dsimp only [γ]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hnum : -((Real.sin (Real.pi * a) : ℂ) * Real.sin (Real.pi * b)) * ((α - γ) * (β - γ)) =
      -((α - 1) * (β - 1)) * γ * ((Real.sin (Real.pi * (a - c)) : ℂ) * Real.sin (Real.pi * (b - c))) := by
    rw [eα1, eβ1, eαγ, eβγ]
    calc -((Real.sin (Real.pi * a) : ℂ) * Real.sin (Real.pi * b)) *
          ((2 * I * Real.sin (Real.pi * (a - c)) * exp (Real.pi * I * (a + c))) *
           (2 * I * Real.sin (Real.pi * (b - c)) * exp (Real.pi * I * (b + c))))
        = -(4 * I ^ 2 * Real.sin (Real.pi * a) * Real.sin (Real.pi * b) *
            Real.sin (Real.pi * (a - c)) * Real.sin (Real.pi * (b - c))) *
          (exp (Real.pi * I * (a + c)) * exp (Real.pi * I * (b + c))) := by ring
      _ = -(4 * I ^ 2 * Real.sin (Real.pi * a) * Real.sin (Real.pi * b) *
            Real.sin (Real.pi * (a - c)) * Real.sin (Real.pi * (b - c))) *
          (exp (Real.pi * I * a) * exp (Real.pi * I * b) * γ) := by rw [← hexp_cancel]
      _ = -((2 * I * Real.sin (Real.pi * a) * exp (Real.pi * I * a)) *
            (2 * I * Real.sin (Real.pi * b) * exp (Real.pi * I * b))) * γ *
          ((Real.sin (Real.pi * (a - c)) : ℂ) * Real.sin (Real.pi * (b - c))) := by ring
  dsimp only [val]
  rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [div_eq_iff hden2]
  apply mul_right_cancel₀ hden1
  calc -((Real.sin (Real.pi * a) : ℂ) * Real.sin (Real.pi * b)) * ((α - γ) * (β - γ))
      = -((α - 1) * (β - 1)) * γ *
          ((Real.sin (Real.pi * (a - c)) : ℂ) * Real.sin (Real.pi * (b - c))) := hnum
    _ = -((α - 1) * (β - 1) / ((α - γ) * (β - γ))) * γ *
          ((Real.sin (Real.pi * (a - c)) : ℂ) * Real.sin (Real.pi * (b - c))) *
          ((α - γ) * (β - γ)) := by
        field_simp [hden1]

/-! ### Part 2: Levelt Companion Matrices and Unitary Conjugation -/

def compM0 (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -γ; 1, 1 + γ]
def compMinf (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(α * β); 1, α + β]
def conjQ (γ : ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-γ, -(r : ℂ)⁻¹; 1, (r : ℂ)⁻¹]
def conjQinv (γ : ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - γ)⁻¹ • !![1, 1; -(r : ℂ), -(r : ℂ) * γ]

private lemma conj_exp_two_pi_I (t : ℝ) :
    starRingEnd ℂ (exp (2 * Real.pi * I * t)) = (exp (2 * Real.pi * I * t))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma levelt_unitary {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hlo : min a b < c) (hhi : c < max a b) :
    let α := exp (2 * Real.pi * I * a)
    let β := exp (2 * Real.pi * I * b)
    let γ := exp (2 * Real.pi * I * c)
    ∃ r : ℝ, 0 < r ∧
      conjQinv γ r * conjQ γ r = 1 ∧
      conjQ γ r * conjQinv γ r = 1 ∧
      conjQinv γ r * compM0 γ * conjQ γ r = !![1, 0; 0, γ] ∧
      (conjQinv γ r * compM0 γ * conjQ γ r).conjTranspose *
        (conjQinv γ r * compM0 γ * conjQ γ r) = 1 ∧
      (conjQinv γ r * compMinf α β * conjQ γ r).conjTranspose *
        (conjQinv γ r * compMinf α β * conjQ γ r) = 1 := by
  intro α β γ
  obtain ⟨hα1, hβ1, hγ1, hαγ, hβγ, _, r, hr, hρ⟩ :=
    rho_real_pos ha0 ha1 hb0 hb1 hc0 hc1 hlo hhi
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hα0 : α ≠ 0 := Complex.exp_ne_zero _
  have hβ0 : β ≠ 0 := Complex.exp_ne_zero _
  have hγ0 : γ ≠ 0 := Complex.exp_ne_zero _
  have hαc : starRingEnd ℂ α = α⁻¹ := conj_exp_two_pi_I a
  have hβc : starRingEnd ℂ β = β⁻¹ := conj_exp_two_pi_I b
  have hγc : starRingEnd ℂ γ = γ⁻¹ := conj_exp_two_pi_I c
  have hrc : starRingEnd ℂ (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hQ1 : conjQinv γ r * conjQ γ r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjQinv, conjQ, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h1γ, hrC] <;> ring
  have hQ2 : conjQ γ r * conjQinv γ r = 1 := mul_eq_one_comm.mp hQ1
  have hU0 : conjQinv γ r * compM0 γ * conjQ γ r = !![1, 0; 0, γ] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjQinv, conjQ, compM0, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h1γ, hrC] <;> ring
  have hU0u : (conjQinv γ r * compM0 γ * conjQ γ r).conjTranspose *
      (conjQinv γ r * compM0 γ * conjQ γ r) = 1 := by
    rw [hU0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, hγc, inv_mul_cancel₀ hγ0]
  let a₀ : ℂ := (α + β - γ - α * β) / (1 - γ)
  let b₀ : ℂ := -((α - 1) * (β - 1)) / ((r : ℂ) * (1 - γ))
  let c₀ : ℂ := (r : ℂ) * (α - γ) * (β - γ) / (1 - γ)
  let d₀ : ℂ := (α * β - γ * (α + β - 1)) / (1 - γ)
  have hUinf_val : conjQinv γ r * compMinf α β * conjQ γ r = !![a₀, b₀; c₀, d₀] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a₀, b₀, c₀, d₀, conjQinv, conjQ, compMinf, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h1γ, hrC] <;> ring
  have h1γc : starRingEnd ℂ (1 - γ) = -(1 - γ) / γ := by
    simp [hγc]; field_simp [hγ0]
  have hαγ0 : α - γ ≠ 0 := sub_ne_zero.mpr hαγ
  have hβγ0 : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  have hr2 : (r : ℂ) ^ 2 * ((α - γ) * (β - γ)) = -((α - 1) * (β - 1)) * γ := by
    change (r : ℂ) ^ 2 = -((α - 1) * (β - 1) / ((α - γ) * (β - γ))) * γ at hρ
    rw [hρ]; field_simp [hαγ0, hβγ0]
  have hca : starRingEnd ℂ a₀ = d₀ / (α * β) := by
    dsimp only [a₀, d₀]
    rw [map_div₀, h1γc]
    simp only [map_sub, map_add, map_mul, hαc, hβc, hγc]
    field_simp [h1γ, hα0, hβ0, hγ0]; all_goals ring
  have hcd : starRingEnd ℂ d₀ = a₀ / (α * β) := by
    dsimp only [a₀, d₀]
    rw [map_div₀, h1γc]
    simp only [map_sub, map_add, map_mul, map_one, hαc, hβc, hγc]
    field_simp [h1γ, hα0, hβ0, hγ0]; all_goals ring
  have hcb : starRingEnd ℂ b₀ = -c₀ / (α * β) := by
    dsimp only [b₀, c₀]
    rw [map_div₀, map_mul, hrc, h1γc]
    simp only [map_neg, map_mul, map_sub, map_one, hαc, hβc, hγc]
    field_simp [h1γ, hα0, hβ0, hγ0, hrC]
    linear_combination hr2
  have hcc : starRingEnd ℂ c₀ = -b₀ / (α * β) := by
    dsimp only [b₀, c₀]
    rw [map_div₀, h1γc]
    simp only [map_neg, map_mul, map_sub, map_one, hαc, hβc, hγc, hrc]
    field_simp [h1γ, hα0, hβ0, hγ0, hrC]
    linear_combination -hr2
  have hdet : a₀ * d₀ - b₀ * c₀ = α * β := by
    dsimp only [a₀, b₀, c₀, d₀]
    have h1γ2 : (1 - γ) ^ 2 ≠ 0 := pow_ne_zero 2 h1γ
    apply mul_left_cancel₀ h1γ2
    generalize hg : (1 - γ : ℂ) = g at h1γ h1γ2 ⊢
    field_simp [h1γ, hrC]
    rw [← hg]; ring
  have hUinf_u : (conjQinv γ r * compMinf α β * conjQ γ r).conjTranspose *
      (conjQinv γ r * compMinf α β * conjQ γ r) = 1 := by
    rw [hUinf_val]
    have hct : (!![a₀, b₀; c₀, d₀] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (α * β)⁻¹ • !![d₀, -b₀; -c₀, a₀] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [conjTranspose_apply, star_def, hca, hcb, hcc, hcd, div_eq_inv_mul]
    rw [hct]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hα0, hβ0]; linear_combination hdet
    · ring
    · ring
    · field_simp [hα0, hβ0]; linear_combination hdet
  exact ⟨r, hr, hQ1, hQ2, hU0, hU0u, hUinf_u⟩

/-! ### Part 3: Unitary Norm Bound and Vandermonde Finiteness in `ℤ[ζ_D]` -/

private lemma unitary_entry_norm_le_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) (i j : Fin 2) : ‖U i j‖ ≤ 1 := by
  have hjj := congrArg Complex.re (congrFun₂ hU j j)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Fin.sum_univ_two, Complex.add_re] at hjj
  have hterm (k : Fin 2) : (star (U k j) * U k j).re = Complex.normSq (U k j) := by
    rw [star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hterm 0, hterm 1] at hjj
  have hsq : Complex.normSq (U i j) ≤ 1 := by
    fin_cases i
    · change Complex.normSq (U 0 j) ≤ 1; linarith [Complex.normSq_nonneg (U 1 j)]
    · change Complex.normSq (U 1 j) ≤ 1; linarith [Complex.normSq_nonneg (U 0 j)]
  rw [Complex.norm_def]
  exact Real.sqrt_le_one.mpr hsq

private lemma conj_entry_norm_bound {Q Qinv U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : Matrix (Fin 2) (Fin 2) ℂ,
      V.conjTranspose * V = 1 → ∀ i j : Fin 2, ‖(Q * V * Qinv) i j‖ ≤ B := by
  let B : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, ‖Q a b‖ * ‖Qinv c d‖
  refine ⟨B, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _), fun V hV i j => ?_⟩
  calc ‖(Q * V * Qinv) i j‖
      = ‖∑ k : Fin 2, (∑ l : Fin 2, Q i l * V l k) * Qinv k j‖ := by
          simp [Matrix.mul_apply]
    _ ≤ ∑ k : Fin 2, ‖(∑ l : Fin 2, Q i l * V l k) * Qinv k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin 2, ‖∑ l : Fin 2, Q i l * V l k‖ * ‖Qinv k j‖ := by
          simp only [norm_mul]
    _ ≤ ∑ k : Fin 2, (∑ l : Fin 2, ‖Q i l * V l k‖) * ‖Qinv k j‖ := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ∑ k : Fin 2, (∑ l : Fin 2, ‖Q i l‖) * ‖Qinv k j‖ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun l _ => ?_) (norm_nonneg _)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (unitary_entry_norm_le_one hV l k)
    _ = ∑ k : Fin 2, ∑ l : Fin 2, ‖Q i l‖ * ‖Qinv k j‖ := by
          simp only [Finset.sum_mul]
    _ ≤ B := by
          -- Every term ‖Q i l‖ * ‖Qinv k j‖ appears inside the 4-fold nonnegative sum B
          have hnonneg : ∀ a b c d : Fin 2, 0 ≤ ‖Q a b‖ * ‖Qinv c d‖ :=
            fun a b c d => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [B]
          calc ∑ k : Fin 2, ∑ l : Fin 2, ‖Q i l‖ * ‖Qinv k j‖
              = ∑ l : Fin 2, ∑ k : Fin 2, ‖Q i l‖ * ‖Qinv k j‖ := Finset.sum_comm
            _ ≤ ∑ l : Fin 2, ∑ k : Fin 2, ∑ d : Fin 2, ‖Q i l‖ * ‖Qinv k d‖ :=
                Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ =>
                  Finset.single_le_sum (fun d _ => hnonneg i l k d) (Finset.mem_univ j)
            _ ≤ ∑ a : Fin 2, ∑ l : Fin 2, ∑ k : Fin 2, ∑ d : Fin 2, ‖Q a l‖ * ‖Qinv k d‖ :=
                Finset.single_le_sum
                  (fun a _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ =>
                    Finset.sum_nonneg fun d _ => hnonneg a l k d)
                  (Finset.mem_univ i)

def evalZeta (D k : ℕ) : ℤ[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) (exp (2 * Real.pi * I * (k : ℂ) / (D : ℂ)))

private lemma evalZeta_X_pow (D k n : ℕ) :
    evalZeta D k (X ^ n) = exp (2 * Real.pi * I * (k : ℂ) / (D : ℂ)) ^ n := by
  simp [evalZeta]

/-- Finiteness of bounded algebraic integers in `ℤ[ζ_D]` via Vandermonde inversion. -/
private lemma finite_bounded_cyclotomic {D : ℕ} (hD : 2 ≤ D) (B : ℝ) :
    Set.Finite {z : ℂ | ∃ P : ℤ[X], z = evalZeta D 1 P ∧
      ∀ k : ℕ, k.Coprime D → ‖evalZeta D k P‖ ≤ B} := by
  let ζ : ℂ := exp (2 * Real.pi * I / (D : ℂ))
  have hDpos : 0 < D := by omega
  have hprim : IsPrimitiveRoot ζ D := Complex.isPrimitiveRoot_exp D hDpos.ne'
  have hζk (k : ℕ) : exp (2 * Real.pi * I * (k : ℂ) / (D : ℂ)) = ζ ^ k := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  let d := Nat.totient D
  let Φ : ℤ[X] := Polynomial.cyclotomic D ℤ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic D ℤ
  have hΦ_deg : Φ.natDegree = d := Polynomial.natDegree_cyclotomic D ℤ
  have hΦ_eval : ∀ k : ℕ, k.Coprime D → evalZeta D k Φ = 0 := by
    intro k hk
    have hpk : IsPrimitiveRoot (ζ ^ k) D := hprim.pow_of_coprime k hk
    have : NeZero (D : ℂ) := ⟨Nat.cast_ne_zero.mpr hDpos.ne'⟩
    have hrt : Polynomial.IsRoot (Polynomial.cyclotomic D ℂ) (ζ ^ k) :=
      (Polynomial.isRoot_cyclotomic_iff (n := D) (μ := ζ ^ k)).mpr hpk
    have hmap : Φ.map (Int.castRingHom ℂ) = Polynomial.cyclotomic D ℂ :=
      Polynomial.map_cyclotomic_int D ℂ
    simp only [evalZeta, hζk k, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map, hmap]
    exact hrt
  -- Equiv between Fin d and (ZMod D)ˣ
  haveI : NeZero D := ⟨hDpos.ne'⟩
  let e : Fin d ≃ (ZMod D)ˣ :=
    (Fintype.equivFinOfCardEq (ZMod.card_units_eq_totient D)).symm
  let pts : Fin d → ℂ := fun i => ζ ^ ((e i : ZMod D).val)
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have hi_lt : (e i : ZMod D).val ∈ (Finset.range D : Set ℕ) := by simpa using ZMod.val_lt (e i : ZMod D)
    have hj_lt : (e j : ZMod D).val ∈ (Finset.range D : Set ℕ) := by simpa using ZMod.val_lt (e j : ZMod D)
    have hval_eq : (e i : ZMod D).val = (e j : ZMod D).val :=
      hprim.injOn_pow hi_lt hj_lt hij
    have hz_eq : (e i : ZMod D) = (e j : ZMod D) :=
      (ZMod.val_injective D) hval_eq
    exact e.injective (Units.ext hz_eq)
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde pts
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hpts_inj
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  -- Bound integer coefficients of R = P %ₘ Φ
  let C_inv : ℝ := ∑ j : Fin d, ∑ i : Fin d, ‖V⁻¹ j i‖
  let M : ℕ := Nat.ceil (C_inv * max B 0) + 1
  -- The image of functions Fin d → Icc (-M : ℤ) M under c ↦ ∑ j, (c j : ℂ) * ζ ^ j is finite!
  let S_fin : Set (Fin d → ℤ) := {c | ∀ j, c j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)}
  have hS_fin : S_fin.Finite := by
    have : S_fin = Set.pi Set.univ (fun _ : Fin d => (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ)) := by
      ext c; simp only [S_fin, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe]
    rw [this]
    exact Set.Finite.pi fun _ => Finset.finite_toSet _
  refine (hS_fin.image (fun c : Fin d → ℤ => ∑ j : Fin d, (c j : ℂ) * ζ ^ (j : ℕ))).subset ?_
  rintro z ⟨P, rfl, hP⟩
  let R : ℤ[X] := P %ₘ Φ
  let c : Fin d → ℤ := fun j => R.coeff (j : ℕ)
  have hR_eq : ∀ k : ℕ, k.Coprime D → evalZeta D k P = evalZeta D k R := by
    intro k hk
    have hdiv := Polynomial.modByMonic_add_div P Φ
    have h := congrArg (evalZeta D k) hdiv
    simp only [map_add, map_mul, hΦ_eval k hk, zero_mul, add_zero] at h
    exact h.symm
  have hR_eval (k : ℕ) : evalZeta D k R = ∑ j : Fin d, (c j : ℂ) * (ζ ^ k) ^ (j : ℕ) := by
    have hd_pos : 0 < d := Nat.totient_pos.mpr hDpos
    have hR_lt : R.natDegree < d := by
      by_cases hR0 : R = 0
      · simp [hR0, hd_pos]
      · have hlt := Polynomial.degree_modByMonic_lt P hΦ_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hΦ_monic.ne_zero,
          hΦ_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hsum_R : evalZeta D k R = ∑ j ∈ Finset.range d, (R.coeff j : ℂ) * (ζ ^ k) ^ j := by
      simp only [evalZeta, hζk k, Polynomial.coe_eval₂RingHom]
      rw [Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom ℂ) (x := ζ ^ k) hR_lt]
      simp
    rw [hsum_R, Fin.sum_univ_eq_sum_range (fun j => (R.coeff j : ℂ) * (ζ ^ k) ^ j) d]
  refine ⟨c, ?_, ?_⟩
  · intro j
    rw [Finset.mem_Icc]
    -- Show V *ᵥ (fun j => (c j : ℂ)) = fun i => evalZeta D (e i).val P
    have hsys : V *ᵥ (fun l : Fin d => (c l : ℂ)) = fun i : Fin d => evalZeta D (e i : ZMod D).val P := by
      ext i
      have hcop : ((e i : ZMod D).val).Coprime D := ZMod.val_coe_unit_coprime (e i)
      rw [hR_eq _ hcop, hR_eval]
      simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, pts]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hcj : (c j : ℂ) = ∑ i : Fin d, V⁻¹ j i * evalZeta D (e i : ZMod D).val P := by
      have h := congrFun (congrArg (V⁻¹ *ᵥ ·) hsys) j
      rw [mulVec_mulVec, hVinv, one_mulVec] at h
      simpa [Matrix.mulVec, dotProduct] using h
    have hnorm : |(c j : ℝ)| ≤ C_inv * max B 0 := by
      have h1 : |(c j : ℝ)| = ‖(c j : ℂ)‖ := by rw [← Complex.ofReal_intCast, Complex.norm_real]; rfl
      rw [h1, hcj]
      calc ‖∑ i : Fin d, V⁻¹ j i * evalZeta D (e i : ZMod D).val P‖
          ≤ ∑ i : Fin d, ‖V⁻¹ j i * evalZeta D (e i : ZMod D).val P‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖V⁻¹ j i‖ * ‖evalZeta D (e i : ZMod D).val P‖ := by simp only [norm_mul]
        _ ≤ ∑ i : Fin d, ‖V⁻¹ j i‖ * max B 0 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact le_trans (hP _ (ZMod.val_coe_unit_coprime (e i))) (le_max_left B 0)
        _ = (∑ i : Fin d, ‖V⁻¹ j i‖) * max B 0 := by rw [← Finset.sum_mul]
        _ ≤ C_inv * max B 0 := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
              (Finset.mem_univ j))
            (le_max_right B 0)
    have hltM : |(c j : ℝ)| < (M : ℝ) := by
      have hc := Nat.le_ceil (C_inv * max B 0)
      dsimp only [M]; push_cast; linarith
    have hbounds := abs_lt.mp hltM
    constructor
    · exact_mod_cast hbounds.1.le
    · exact_mod_cast hbounds.2.le
  · have h1 := hR_eq 1 (Nat.coprime_one_left D)
    rw [h1, hR_eval 1]
    simp

/-! ### Part 4: The Main Interlacing Classification Dichotomy -/

private lemma exp_pow_eq_one_iff_dvd {D : ℕ} (hD : 0 < D) (m : ℕ) (X : ℤ) :
    exp (2 * Real.pi * I * ((X : ℂ) / (D : ℂ))) ^ m = 1 ↔ (D : ℤ) ∣ (m : ℤ) * X := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have heq : ((m : ℂ) * (X : ℂ)) / (D : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2piI
      linear_combination hn
    have heq2 : (m : ℂ) * (X : ℂ) = (D : ℂ) * (n : ℂ) := by
      rw [div_eq_iff hDne] at heq; linear_combination heq
    have hint : (m : ℤ) * X = (D : ℤ) * n := by exact_mod_cast heq2
    exact ⟨n, hint⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have heq : (m : ℂ) * (X : ℂ) = (D : ℂ) * (n : ℂ) := by exact_mod_cast hn
    calc (m : ℂ) * (2 * Real.pi * I * ((X : ℂ) / (D : ℂ)))
        = 2 * Real.pi * I * (((m : ℂ) * (X : ℂ)) / (D : ℂ)) := by ring
      _ = 2 * Real.pi * I * (n : ℂ) := by rw [heq, mul_div_cancel_left₀ _ hDne]
      _ = (n : ℂ) * (2 * Real.pi * I) := by ring

private lemma exp_mod_eq {D : ℕ} (hD : 0 < D) (X : ℤ) :
    exp (2 * Real.pi * I * (((X % (D : ℤ) : ℤ) : ℂ) / (D : ℂ))) =
      exp (2 * Real.pi * I * ((X : ℂ) / (D : ℂ))) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(X / (D : ℤ)), ?_⟩
  have hdiv : ((X % (D : ℤ) : ℤ) : ℂ) = (X : ℂ) - (D : ℂ) * ((X / (D : ℤ) : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv X (D : ℤ)
    have hc : (((X % (D : ℤ) : ℤ) : ℂ) + (D : ℂ) * ((X / (D : ℤ) : ℤ) : ℂ)) = (X : ℂ) := by
      exact_mod_cast h
    linear_combination hc
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hdiv]; push_cast; field_simp [hDne]; ring

set_option maxHeartbeats 800000 in
theorem interlacing_dichotomy {D : ℕ} {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces D A B C) :
    ((D : ℤ) ∣ 2 * C ∧ (D : ℤ) ∣ 2 * (B - A)) ∨
    ((D : ℤ) ∣ 2 * C ∧ (D : ℤ) ∣ 2 * (A + B - C)) ∨
    ((D : ℤ) ∣ 2 * (B - A) ∧ (D : ℤ) ∣ 2 * (A + B - C)) ∨
    ((∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (D : ℤ) ∣ (m : ℤ) * C) ∧
     (∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (D : ℤ) ∣ (m : ℤ) * (B - A)) ∧
     (∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (D : ℤ) ∣ (m : ℤ) * (A + B - C))) := by
  classical
  rcases hI with ⟨hD2, hndA, hndB, hndC, hint⟩
  have hDpos : 0 < D := by omega
  have hDreal : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  -- Unified real/complex residue definitions so all terms match definitionally!
  let a_k (k : ℕ) : ℝ := ((k * A % (D : ℤ) : ℤ) : ℝ) / (D : ℝ)
  let b_k (k : ℕ) : ℝ := ((k * B % (D : ℤ) : ℤ) : ℝ) / (D : ℝ)
  let c_k (k : ℕ) : ℝ := ((k * C % (D : ℤ) : ℤ) : ℝ) / (D : ℝ)
  have hres : ∀ k : ℕ, k.Coprime D →
      0 < a_k k ∧ a_k k < 1 ∧ 0 < b_k k ∧ b_k k < 1 ∧ 0 < c_k k ∧ c_k k < 1 ∧
      min (a_k k) (b_k k) < c_k k ∧ c_k k < max (a_k k) (b_k k) := by
    intro k hk
    have hcop_int : ∀ X : ℤ, ¬ ((D : ℤ) ∣ X) → 0 < (k * X % (D : ℤ)) ∧ (k * X % (D : ℤ)) < D := by
      intro X hnd
      have hge : 0 ≤ (k * X) % (D : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (k * X) % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ (by omega)
      refine ⟨lt_of_le_of_ne hge (fun he => hnd ?_), hlt⟩
      have hdvd : (D : ℤ) ∣ (k : ℤ) * X := Int.dvd_of_emod_eq_zero he.symm
      have hcopZ : IsCoprime (D : ℤ) (k : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hk.symm)
      exact hcopZ.dvd_of_dvd_mul_left hdvd
    have hA' := hcop_int A hndA
    have hB' := hcop_int B hndB
    have hC' := hcop_int C hndC
    have hord := hint k hk
    refine ⟨div_pos (Int.cast_pos.mpr hA'.1) hDreal, (div_lt_one hDreal).mpr (by exact_mod_cast hA'.2),
      div_pos (Int.cast_pos.mpr hB'.1) hDreal, (div_lt_one hDreal).mpr (by exact_mod_cast hB'.2),
      div_pos (Int.cast_pos.mpr hC'.1) hDreal, (div_lt_one hDreal).mpr (by exact_mod_cast hC'.2), ?_, ?_⟩
    · rw [min_lt_iff]
      rcases min_lt_iff.mp hord.1 with h | h
      · exact Or.inl (div_lt_div_of_pos_right (by exact_mod_cast h) hDreal)
      · exact Or.inr (div_lt_div_of_pos_right (by exact_mod_cast h) hDreal)
    · rw [lt_max_iff]
      rcases lt_max_iff.mp hord.2 with h | h
      · exact Or.inl (div_lt_div_of_pos_right (by exact_mod_cast h) hDreal)
      · exact Or.inr (div_lt_div_of_pos_right (by exact_mod_cast h) hDreal)
  -- Concrete polynomial companion matrices in M₂(ℤ[X])
  let a0 : ℕ := (A % (D : ℤ)).toNat
  let b0 : ℕ := (B % (D : ℤ)).toNat
  let c0 : ℕ := (C % (D : ℤ)).toNat
  have ha0_eq : (a0 : ℤ) = A % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb0_eq : (b0 : ℤ) = B % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hc0_eq : (c0 : ℤ) = C % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let M0_poly : Matrix (Fin 2) (Fin 2) ℤ[X] := !![0, -X ^ c0; 1, 1 + X ^ c0]
  let Minf_poly : Matrix (Fin 2) (Fin 2) ℤ[X] := !![0, -X ^ (a0 + b0); 1, X ^ a0 + X ^ b0]
  have heval_pow : ∀ (k : ℕ) (X : ℤ) (n : ℕ), (n : ℤ) = X % (D : ℤ) →
      evalZeta D k (Polynomial.X ^ n) =
        exp (2 * Real.pi * I * ((((k * X % (D : ℤ) : ℤ) : ℝ) / (D : ℝ) : ℝ) : ℂ)) := by
    intro k X n hn
    rw [evalZeta_X_pow, ← Complex.exp_nat_mul]
    have h1 : (n : ℂ) * (2 * Real.pi * I * (k : ℂ) / (D : ℂ)) =
        2 * Real.pi * I * (((k : ℂ) * ((X % (D : ℤ) : ℤ) : ℂ)) / (D : ℂ)) := by
      have hnC : (n : ℂ) = ((X % (D : ℤ) : ℤ) : ℂ) := by exact_mod_cast hn
      rw [hnC]; ring
    rw [h1]
    have h2 : exp (2 * Real.pi * I * (((k : ℂ) * ((X % (D : ℤ) : ℤ) : ℂ)) / (D : ℂ))) =
        exp (2 * Real.pi * I * ((((k : ℤ) * X : ℤ) : ℂ) / (D : ℂ))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(k : ℤ) * (X / (D : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv X (D : ℤ)
      have hc : ((X % (D : ℤ) : ℤ) : ℂ) = (X : ℂ) - (D : ℂ) * ((X / (D : ℤ) : ℤ) : ℂ) := by
        have h' : (((X % (D : ℤ) : ℤ) : ℂ) + (D : ℂ) * ((X / (D : ℤ) : ℤ) : ℂ)) = (X : ℂ) := by
          exact_mod_cast hdiv
        linear_combination h'
      rw [hc]; push_cast; field_simp [hDne]; ring
    rw [h2, ← exp_mod_eq hDpos ((k : ℤ) * X)]
    congr 1; push_cast; ring
  have hM0_map (k : ℕ) : M0_poly.map (evalZeta D k) =
      compM0 (exp (2 * Real.pi * I * (c_k k : ℂ))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M0_poly, compM0, c_k, heval_pow k C c0 hc0_eq]
  have hMinf_map (k : ℕ) : Minf_poly.map (evalZeta D k) =
      compMinf (exp (2 * Real.pi * I * (a_k k : ℂ)))
               (exp (2 * Real.pi * I * (b_k k : ℂ))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Minf_poly, compMinf, a_k, b_k, pow_add, heval_pow k A a0 ha0_eq, heval_pow k B b0 hb0_eq]
  -- Multiplicative submonoid generated by {M0_poly, Minf_poly}
  let SubM : Submonoid (Matrix (Fin 2) (Fin 2) ℤ[X]) := Submonoid.closure {M0_poly, Minf_poly}
  -- For EVERY k coprime to D, pick the unitary conjugator Q_k and its uniform norm bound B_k
  have hconj_k : ∀ k : ℕ, k.Coprime D →
      ∃ (Q Qinv : Matrix (Fin 2) (Fin 2) ℂ) (B : ℝ),
        Qinv * Q = 1 ∧ Q * Qinv = 1 ∧
        (∀ W ∈ SubM,
          (Qinv * W.map (evalZeta D k) * Q).conjTranspose *
            (Qinv * W.map (evalZeta D k) * Q) = 1 ∧
          ∀ i j : Fin 2, ‖(W.map (evalZeta D k)) i j‖ ≤ B) := by
    intro k hk
    have hrk := hres k hk
    obtain ⟨r, hr, hQ1, hQ2, _, hU0u, hUinfu⟩ :=
      levelt_unitary hrk.1 hrk.2.1 hrk.2.2.1 hrk.2.2.2.1 hrk.2.2.2.2.1 hrk.2.2.2.2.2.1
        hrk.2.2.2.2.2.2.1 hrk.2.2.2.2.2.2.2
    let γk := exp (2 * Real.pi * I * (c_k k : ℂ))
    let Q := conjQ γk r
    let Qinv := conjQinv γk r
    change Qinv * Q = 1 at hQ1
    change Q * Qinv = 1 at hQ2
    obtain ⟨B, _, hB⟩ := conj_entry_norm_bound (Q := Q) (Qinv := Qinv) hU0u
    refine ⟨Q, Qinv, B, hQ1, hQ2, fun W hW => ?_⟩
    have hunit : (Qinv * W.map (evalZeta D k) * Q).conjTranspose *
        (Qinv * W.map (evalZeta D k) * Q) = 1 := by
      induction hW using Submonoid.closure_induction with
      | mem X hX =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
        rcases hX with rfl | rfl
        · rw [hM0_map]; exact hU0u
        · rw [hMinf_map]; exact hUinfu
      | one =>
        have h1m : (1 : Matrix (Fin 2) (Fin 2) ℤ[X]).map (evalZeta D k) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [h1m, Matrix.mul_one, hQ1]
        simp
      | mul X Y _ _ hX hY =>
        have hmul : (X * Y).map (evalZeta D k) = X.map (evalZeta D k) * Y.map (evalZeta D k) := by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hconj_mul : Qinv * (X.map (evalZeta D k) * Y.map (evalZeta D k)) * Q =
            (Qinv * X.map (evalZeta D k) * Q) * (Qinv * Y.map (evalZeta D k) * Q) := by
          calc Qinv * (X.map (evalZeta D k) * Y.map (evalZeta D k)) * Q
              = Qinv * X.map (evalZeta D k) * (Q * Qinv) * Y.map (evalZeta D k) * Q := by
                  rw [hQ2]; simp [Matrix.mul_assoc]
            _ = (Qinv * X.map (evalZeta D k) * Q) * (Qinv * Y.map (evalZeta D k) * Q) := by
                  simp [Matrix.mul_assoc]
        rw [hmul, hconj_mul, conjTranspose_mul]
        calc (Qinv * Y.map (evalZeta D k) * Q).conjTranspose *
              (Qinv * X.map (evalZeta D k) * Q).conjTranspose *
              ((Qinv * X.map (evalZeta D k) * Q) * (Qinv * Y.map (evalZeta D k) * Q))
            = (Qinv * Y.map (evalZeta D k) * Q).conjTranspose *
              ((Qinv * X.map (evalZeta D k) * Q).conjTranspose *
                (Qinv * X.map (evalZeta D k) * Q)) *
              (Qinv * Y.map (evalZeta D k) * Q) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hX, Matrix.mul_one, hY]
    refine ⟨hunit, fun i j => ?_⟩
    have hrec : W.map (evalZeta D k) = Q * (Qinv * W.map (evalZeta D k) * Q) * Qinv := by
      calc W.map (evalZeta D k)
          = (Q * Qinv) * W.map (evalZeta D k) * (Q * Qinv) := by rw [hQ2]; simp
        _ = Q * (Qinv * W.map (evalZeta D k) * Q) * Qinv := by simp [Matrix.mul_assoc]
    rw [hrec]
    exact hB _ hunit i j
  -- Global uniform bound B_all over all units mod D
  haveI : NeZero D := ⟨hDpos.ne'⟩
  let Bk (u : (ZMod D)ˣ) : ℝ := (hconj_k (u : ZMod D).val (ZMod.val_coe_unit_coprime u)).choose_spec.choose_spec.choose
  let B_all : ℝ := ∑ u : (ZMod D)ˣ, max (Bk u) 0
  have hbound_all : ∀ W ∈ SubM, ∀ (i j : Fin 2) (k : ℕ), k.Coprime D →
      ‖evalZeta D k (W i j)‖ ≤ B_all := by
    intro W hW i j k hk
    let u : (ZMod D)ˣ := ZMod.unitOfCoprime k hk
    have hu_val : (u : ZMod D).val = k % D := by
      change (k : ZMod D).val = k % D
      exact ZMod.val_natCast D k
    have heval_mod : evalZeta D k (W i j) = evalZeta D (k % D) (W i j) := by
      have hexp : exp (2 * Real.pi * I * (k : ℂ) / (D : ℂ)) =
          exp (2 * Real.pi * I * ((k % D : ℕ) : ℂ) / (D : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        set q : ℕ := k / D
        refine ⟨(q : ℤ), ?_⟩
        have hdiv : (k : ℂ) = ((k % D : ℕ) : ℂ) + (D : ℂ) * (q : ℂ) := by
          have : k = k % D + D * q := (Nat.mod_add_div k D).symm
          exact_mod_cast this
        rw [hdiv]; push_cast; field_simp [hDne]
      dsimp only [evalZeta]
      simp only [Polynomial.coe_eval₂RingHom, hexp]
    rw [heval_mod, ← hu_val]
    have hspec := (hconj_k (u : ZMod D).val (ZMod.val_coe_unit_coprime u)).choose_spec.choose_spec.choose_spec
    have hle := (hspec.2.2 W hW).2 i j
    exact le_trans hle (le_trans (le_max_left _ 0)
      (Finset.single_le_sum (fun v _ => le_max_right (Bk v) 0) (Finset.mem_univ u)))
  -- Therefore the set of evaluated matrices {W.map (evalZeta D 1) | W ∈ SubM} is FINITE!
  have hE_fin : Set.Finite {M : Matrix (Fin 2) (Fin 2) ℂ | ∃ W ∈ SubM, M = W.map (evalZeta D 1)} := by
    let E1 := {z : ℂ | ∃ P : ℤ[X], z = evalZeta D 1 P ∧ ∀ k : ℕ, k.Coprime D → ‖evalZeta D k P‖ ≤ B_all}
    have hE1 : E1.Finite := finite_bounded_cyclotomic hD2 B_all
    have hprod : (Set.pi Set.univ fun _ : Fin 2 × Fin 2 => E1).Finite := Set.Finite.pi fun _ => hE1
    refine (hprod.image (fun f : Fin 2 × Fin 2 → ℂ => Matrix.of fun i j => f (i, j))).subset ?_
    rintro M ⟨W, hW, rfl⟩
    refine ⟨fun p => evalZeta D 1 (W p.1 p.2), ?_, ?_⟩
    · intro p _
      exact ⟨W p.1 p.2, rfl, fun k hk => hbound_all W hW p.1 p.2 k hk⟩
    · ext i j; rfl
  -- Fix k = 1 unitary conjugator Q1, Q1inv and build the finite SO(3) subgroup G!
  have hr1 := hres 1 (Nat.coprime_one_left D)
  obtain ⟨r1, hr1_pos, hQ1, hQ1', hU0_1, hU0u_1, hUinfu_1⟩ :=
    levelt_unitary hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2.1 hr1.2.2.2.2.2.1
      hr1.2.2.2.2.2.2.1 hr1.2.2.2.2.2.2.2
  let α1 := exp (2 * Real.pi * I * (a_k 1 : ℂ))
  let β1 := exp (2 * Real.pi * I * (b_k 1 : ℂ))
  let γ1 := exp (2 * Real.pi * I * (c_k 1 : ℂ))
  let Q1 := conjQ γ1 r1
  let Q1inv := conjQinv γ1 r1
  change Q1inv * Q1 = 1 at hQ1
  change Q1 * Q1inv = 1 at hQ1'
  change Q1inv * compM0 γ1 * Q1 = !![1, 0; 0, γ1] at hU0_1
  change (Q1inv * compM0 γ1 * Q1).conjTranspose * (Q1inv * compM0 γ1 * Q1) = 1 at hU0u_1
  change (Q1inv * compMinf α1 β1 * Q1).conjTranspose * (Q1inv * compMinf α1 β1 * Q1) = 1 at hUinfu_1
  let φ (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ := toSO3 (Q1inv * M * Q1)
  have hG_set_fin : (φ '' {M | ∃ W ∈ SubM, M = W.map (evalZeta D 1)}).Finite := hE_fin.image φ
  let G : Finset (Matrix (Fin 3) (Fin 3) ℝ) := hG_set_fin.toFinset
  have hmem_G : ∀ g, g ∈ G ↔ ∃ W ∈ SubM, g = φ (W.map (evalZeta D 1)) := by
    intro g
    simp only [G, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, rfl⟩
    · rintro ⟨W, hW, rfl⟩; exact ⟨W.map (evalZeta D 1), ⟨W, hW, rfl⟩, rfl⟩
  have hunit_1 : ∀ W ∈ SubM,
      (Q1inv * W.map (evalZeta D 1) * Q1).conjTranspose *
        (Q1inv * W.map (evalZeta D 1) * Q1) = 1 := by
    intro W hW
    induction hW using Submonoid.closure_induction with
    | mem X hX =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · rw [hM0_map]; exact hU0u_1
      · rw [hMinf_map]; exact hUinfu_1
    | one =>
      have h1m : (1 : Matrix (Fin 2) (Fin 2) ℤ[X]).map (evalZeta D 1) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1m, Matrix.mul_one, hQ1]
      simp
    | mul X Y _ _ hX hY =>
      have hmul : (X * Y).map (evalZeta D 1) = X.map (evalZeta D 1) * Y.map (evalZeta D 1) := by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hcm : Q1inv * (X.map (evalZeta D 1) * Y.map (evalZeta D 1)) * Q1 =
          (Q1inv * X.map (evalZeta D 1) * Q1) * (Q1inv * Y.map (evalZeta D 1) * Q1) := by
        calc Q1inv * (X.map (evalZeta D 1) * Y.map (evalZeta D 1)) * Q1
            = Q1inv * X.map (evalZeta D 1) * (Q1 * Q1inv) * Y.map (evalZeta D 1) * Q1 := by
                rw [hQ1']; simp [Matrix.mul_assoc]
          _ = (Q1inv * X.map (evalZeta D 1) * Q1) * (Q1inv * Y.map (evalZeta D 1) * Q1) := by
                simp [Matrix.mul_assoc]
      rw [hmul, hcm, conjTranspose_mul]
      calc (Q1inv * Y.map (evalZeta D 1) * Q1).conjTranspose *
            (Q1inv * X.map (evalZeta D 1) * Q1).conjTranspose *
            ((Q1inv * X.map (evalZeta D 1) * Q1) * (Q1inv * Y.map (evalZeta D 1) * Q1))
          = (Q1inv * Y.map (evalZeta D 1) * Q1).conjTranspose *
            ((Q1inv * X.map (evalZeta D 1) * Q1).conjTranspose *
              (Q1inv * X.map (evalZeta D 1) * Q1)) *
            (Q1inv * Y.map (evalZeta D 1) * Q1) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hX, Matrix.mul_one, hY]
  have hG1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ G := by
    rw [hmem_G]
    refine ⟨1, SubM.one_mem, ?_⟩
    have h1m : (1 : Matrix (Fin 2) (Fin 2) ℤ[X]).map (evalZeta D 1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    dsimp only [φ]
    rw [h1m, Matrix.mul_one, hQ1, toSO3_one]
  have hGmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G := by
    intro a ha b hb
    obtain ⟨W1, hW1, rfl⟩ := (hmem_G a).mp ha
    obtain ⟨W2, hW2, rfl⟩ := (hmem_G b).mp hb
    rw [hmem_G]
    refine ⟨W1 * W2, SubM.mul_mem hW1 hW2, ?_⟩
    dsimp only [φ]
    rw [← toSO3_mul (hunit_1 W1 hW1) (hunit_1 W2 hW2)]
    congr 1
    have hmul : (W1 * W2).map (evalZeta D 1) = W1.map (evalZeta D 1) * W2.map (evalZeta D 1) := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul]
    calc Q1inv * W1.map (evalZeta D 1) * Q1 * (Q1inv * W2.map (evalZeta D 1) * Q1)
        = Q1inv * W1.map (evalZeta D 1) * (Q1 * Q1inv) * W2.map (evalZeta D 1) * Q1 := by
            simp [Matrix.mul_assoc]
      _ = Q1inv * (W1.map (evalZeta D 1) * W2.map (evalZeta D 1)) * Q1 := by
            rw [hQ1']; simp [Matrix.mul_assoc]
  have hGSO3 : ∀ a ∈ G, IsSO3 a := by
    intro a ha
    obtain ⟨W, hW, rfl⟩ := (hmem_G a).mp ha
    exact ⟨toSO3_orth (hunit_1 W hW), toSO3_det (hunit_1 W hW)⟩
  have hGinv : ∀ a ∈ G, aᵀ ∈ G := by
    intro a ha
    -- Finite submonoid of SO(3) is closed under transpose: powers repeat!
    have hpowG : ∀ n : ℕ, a ^ n ∈ G := by
      intro n; induction n with
      | zero => exact hG1
      | succ n ih => rw [pow_succ]; exact hGmul _ ih _ ha
    obtain ⟨i₀, j₀, hne₀, hij₀⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨a ^ n, hpowG n⟩ : G))
    have heq₀ : a ^ i₀ = a ^ j₀ := congrArg Subtype.val hij₀
    have hpair : ∃ i j : ℕ, i < j ∧ a ^ i = a ^ j := by
      rcases lt_or_gt_of_ne hne₀ with h | h
      · exact ⟨i₀, j₀, h, heq₀⟩
      · exact ⟨j₀, i₀, h, heq₀.symm⟩
    obtain ⟨i, j, hlt, heq_pow⟩ := hpair
    have ha_orth := (hGSO3 a ha).1
    have hpow_orth : ∀ n : ℕ, (aᵀ) ^ n * a ^ n = 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ']
        calc (aᵀ) ^ n * aᵀ * (a * a ^ n) = (aᵀ) ^ n * (aᵀ * a) * a ^ n := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [ha_orth, Matrix.mul_one, ih]
    have hperiod : a ^ (j - i) = 1 := by
      have hji : a ^ i * a ^ (j - i) = a ^ j := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [← heq_pow] at hji
      have := congrArg ((aᵀ) ^ i * ·) hji
      rw [← Matrix.mul_assoc, hpow_orth i, Matrix.one_mul] at this
      exact this
    have hinv_eq : aᵀ = a ^ (j - i - 1) := by
      have hsplit : a * a ^ (j - i - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j - i), hperiod]
      calc aᵀ = aᵀ * (a * a ^ (j - i - 1)) := by rw [hsplit, Matrix.mul_one]
        _ = (aᵀ * a) * a ^ (j - i - 1) := by rw [Matrix.mul_assoc]
        _ = a ^ (j - i - 1) := by rw [ha_orth, Matrix.one_mul]
    rw [hinv_eq]
    exact hpowG (j - i - 1)
  -- The two generators g₀, ginf ∈ G
  let U0 := Q1inv * compM0 γ1 * Q1
  let Uinf := Q1inv * compMinf α1 β1 * Q1
  let g₀ := toSO3 U0
  let ginf := toSO3 Uinf
  have hg₀ : g₀ ∈ G := by
    rw [hmem_G]; refine ⟨M0_poly, Submonoid.subset_closure (by simp), ?_⟩
    dsimp only [φ, g₀, U0]; rw [hM0_map]
  have hginf : ginf ∈ G := by
    rw [hmem_G]; refine ⟨Minf_poly, Submonoid.subset_closure (by simp), ?_⟩
    dsimp only [φ, ginf, Uinf]; rw [hMinf_map]
  -- Clean power / conjugation helpers (quantifying over fresh `n` to avoid induction generalization)
  have hunit_pow : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U.conjTranspose * U = 1 →
      ∀ n : ℕ, (U ^ n).conjTranspose * U ^ n = 1 := by
    intro U hU n; induction n with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, conjTranspose_mul]
      calc U.conjTranspose * (U ^ k).conjTranspose * (U ^ k * U)
          = U.conjTranspose * ((U ^ k).conjTranspose * U ^ k) * U := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [ihk, Matrix.mul_one, hU]
  have htoSO3_pow : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U.conjTranspose * U = 1 →
      ∀ n : ℕ, toSO3 U ^ n = toSO3 (U ^ n) := by
    intro U hU n; induction n with
    | zero => exact toSO3_one.symm
    | succ k ihk => rw [pow_succ, pow_succ, ihk, ← toSO3_mul (hunit_pow U hU k) hU]
  have hconj_pow_gen : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ),
      (Q1inv * M * Q1) ^ n = Q1inv * M ^ n * Q1 := by
    intro M n; induction n with
    | zero => simp [hQ1]
    | succ k ihk =>
      rw [pow_succ, pow_succ, ihk]
      calc Q1inv * M ^ k * Q1 * (Q1inv * M * Q1)
          = Q1inv * M ^ k * (Q1 * Q1inv) * M * Q1 := by simp [Matrix.mul_assoc]
        _ = Q1inv * (M ^ k * M) * Q1 := by rw [hQ1']; simp [Matrix.mul_assoc]
  have hU0_pow (m : ℕ) : g₀ ^ m = toSO3 (U0 ^ m) := htoSO3_pow U0 hU0u_1 m
  have hUinf_pow (m : ℕ) : ginf ^ m = toSO3 (Uinf ^ m) := htoSO3_pow Uinf hUinfu_1 m
  have hU1_u : (U0.conjTranspose * Uinf).conjTranspose * (U0.conjTranspose * Uinf) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uinf.conjTranspose * U0 * (U0.conjTranspose * Uinf)
        = Uinf.conjTranspose * (U0 * U0.conjTranspose) * Uinf := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [mul_eq_one_comm.mp hU0u_1, Matrix.mul_one, hUinfu_1]
  have hg1_eq : g₀ᵀ * ginf = toSO3 (U0.conjTranspose * Uinf) := by
    have hU0_ct_u : (U0.conjTranspose).conjTranspose * U0.conjTranspose = 1 := by
      rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU0u_1
    have hct : g₀ᵀ = toSO3 U0.conjTranspose := by
      have h1' : g₀ᵀ * g₀ = 1 := toSO3_orth hU0u_1
      calc g₀ᵀ = g₀ᵀ * 1 := (Matrix.mul_one _).symm
        _ = g₀ᵀ * (g₀ * toSO3 U0.conjTranspose) := by
            rw [← toSO3_mul hU0u_1 hU0_ct_u, mul_eq_one_comm.mp hU0u_1, toSO3_one]
        _ = (g₀ᵀ * g₀) * toSO3 U0.conjTranspose := by rw [Matrix.mul_assoc]
        _ = toSO3 U0.conjTranspose := by rw [h1', Matrix.one_mul]
    rw [hct, ← toSO3_mul hU0_ct_u hUinfu_1]
  have hU1_pow (m : ℕ) : (g₀ᵀ * ginf) ^ m = toSO3 ((U0.conjTranspose * Uinf) ^ m) := by
    rw [hg1_eq]; exact htoSO3_pow _ hU1_u m
  -- Now the 3 order-to-divisibility bridges!
  have hα1_eq : α1 = exp (2 * Real.pi * I * ((A : ℂ) / (D : ℂ))) := by
    dsimp only [α1, a_k]; rw [Nat.cast_one, one_mul, ← exp_mod_eq hDpos A]
    congr 1; push_cast; ring
  have hβ1_eq : β1 = exp (2 * Real.pi * I * ((B : ℂ) / (D : ℂ))) := by
    dsimp only [β1, b_k]; rw [Nat.cast_one, one_mul, ← exp_mod_eq hDpos B]
    congr 1; push_cast; ring
  have hγ1_eq : γ1 = exp (2 * Real.pi * I * ((C : ℂ) / (D : ℂ))) := by
    dsimp only [γ1, c_k]; rw [Nat.cast_one, one_mul, ← exp_mod_eq hDpos C]
    congr 1; push_cast; ring
  have hdvd_C : ∀ m : ℕ, g₀ ^ m = 1 → (D : ℤ) ∣ (m : ℤ) * C := by
    intro m hm
    rw [hU0_pow] at hm
    obtain ⟨c, hc⟩ := (toSO3_eq_one_iff (hunit_pow U0 hU0u_1 m)).mp hm
    have hdiag_pow : ∀ n : ℕ, (!![1, 0; 0, γ1] : Matrix (Fin 2) (Fin 2) ℂ) ^ n = !![1, 0; 0, γ1 ^ n] := by
      intro n; induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ihk =>
        rw [pow_succ, ihk, pow_succ]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hU0_pow_val : U0 ^ m = !![1, 0; 0, γ1 ^ m] := by
      have hU0e : U0 = !![1, 0; 0, γ1] := hU0_1
      rw [hU0e]; exact hdiag_pow m
    rw [hU0_pow_val] at hc
    have h00 := congrFun₂ hc 0 0
    have h11 := congrFun₂ hc 1 1
    simp at h00 h11
    have hγm : γ1 ^ m = 1 := by rw [h11, ← h00]
    rw [hγ1_eq] at hγm
    exact (exp_pow_eq_one_iff_dvd hDpos m C).mp hγm
  have hdvd_BA : ∀ m : ℕ, ginf ^ m = 1 → (D : ℤ) ∣ (m : ℤ) * (B - A) := by
    intro m hm
    rw [hUinf_pow] at hm
    obtain ⟨c, hc⟩ := (toSO3_eq_one_iff (hunit_pow Uinf hUinfu_1 m)).mp hm
    have hMpow : compMinf α1 β1 ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hconj_pow : Uinf ^ m = Q1inv * compMinf α1 β1 ^ m * Q1 := hconj_pow_gen (compMinf α1 β1) m
      rw [hconj_pow] at hc
      calc compMinf α1 β1 ^ m
          = (Q1 * Q1inv) * compMinf α1 β1 ^ m * (Q1 * Q1inv) := by rw [hQ1']; simp
        _ = Q1 * (Q1inv * compMinf α1 β1 ^ m * Q1) * Q1inv := by simp [Matrix.mul_assoc]
        _ = Q1 * (c • 1) * Q1inv := by rw [hc]
        _ = c • (Q1 * Q1inv) := by simp
        _ = c • 1 := by rw [hQ1']
    have heig (x y : ℂ) (hxy : x + y = α1 + β1) (hprod : x * y = α1 * β1) :
        ∀ n : ℕ, compMinf α1 β1 ^ n *ᵥ ![-y, 1] = x ^ n • ![-y, 1] := by
      intro n; induction n with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← mulVec_mulVec, ihk, mulVec_smul, pow_succ]
        have hstep : compMinf α1 β1 *ᵥ ![-y, 1] = x • ![-y, 1] := by
          ext i; fin_cases i
          · simp [compMinf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hprod
          · simp [compMinf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hxy
        rw [hstep, smul_smul]
    have h1' := congrFun (heig α1 β1 rfl rfl m) 1
    have h2' := congrFun (heig β1 α1 (add_comm _ _) (mul_comm _ _) m) 1
    rw [hMpow] at h1' h2'
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1' h2'
    have hαβm : (β1 / α1) ^ m = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m (Complex.exp_ne_zero _))]
      exact h2'.symm.trans h1'
    have hdiv_exp : β1 / α1 = exp (2 * Real.pi * I * (((B - A : ℤ) : ℂ) / (D : ℂ))) := by
      rw [hα1_eq, hβ1_eq, ← Complex.exp_sub]; congr 1; push_cast; ring
    rw [hdiv_exp] at hαβm
    exact (exp_pow_eq_one_iff_dvd hDpos m (B - A)).mp hαβm
  have hdvd_ABC : ∀ m : ℕ, (g₀ᵀ * ginf) ^ m = 1 → (D : ℤ) ∣ (m : ℤ) * (A + B - C) := by
    intro m hm
    rw [hU1_pow] at hm
    obtain ⟨c, hc⟩ := (toSO3_eq_one_iff (hunit_pow _ hU1_u m)).mp hm
    -- Compute M1 := (compM0 γ1)⁻¹ * compMinf α1 β1 explicitly: upper triangular !![1, *; 0, α1*β1/γ1]!
    let M0inv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 + γ1) / γ1, 1; -γ1⁻¹, 0]
    have hγ1_ne : γ1 ≠ 0 := Complex.exp_ne_zero _
    have hM0inv : M0inv * compM0 γ1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M0inv, compM0, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hγ1_ne] <;> ring
    have hU0_ct : U0.conjTranspose = Q1inv * M0inv * Q1 := by
      have hprod : (Q1inv * M0inv * Q1) * U0 = 1 := by
        dsimp only [U0]
        calc Q1inv * M0inv * Q1 * (Q1inv * compM0 γ1 * Q1)
            = Q1inv * M0inv * (Q1 * Q1inv) * compM0 γ1 * Q1 := by simp [Matrix.mul_assoc]
          _ = Q1inv * (M0inv * compM0 γ1) * Q1 := by rw [hQ1']; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hM0inv, Matrix.mul_one, hQ1]
      calc U0.conjTranspose = 1 * U0.conjTranspose := (Matrix.one_mul _).symm
        _ = ((Q1inv * M0inv * Q1) * U0) * U0.conjTranspose := by rw [hprod]
        _ = (Q1inv * M0inv * Q1) * (U0 * U0.conjTranspose) := by rw [Matrix.mul_assoc]
        _ = Q1inv * M0inv * Q1 := by rw [mul_eq_one_comm.mp hU0u_1, Matrix.mul_one]
    let M1 := M0inv * compMinf α1 β1
    have hU1_eq : U0.conjTranspose * Uinf = Q1inv * M1 * Q1 := by
      rw [hU0_ct]
      dsimp only [Uinf, M1]
      calc Q1inv * M0inv * Q1 * (Q1inv * compMinf α1 β1 * Q1)
          = Q1inv * M0inv * (Q1 * Q1inv) * compMinf α1 β1 * Q1 := by simp [Matrix.mul_assoc]
        _ = Q1inv * (M0inv * compMinf α1 β1) * Q1 := by rw [hQ1']; simp [Matrix.mul_assoc]
    have hM1pow : M1 ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hconj_pow : (U0.conjTranspose * Uinf) ^ m = Q1inv * M1 ^ m * Q1 := by
        rw [hU1_eq]; exact hconj_pow_gen M1 m
      rw [hconj_pow] at hc
      calc M1 ^ m = (Q1 * Q1inv) * M1 ^ m * (Q1 * Q1inv) := by rw [hQ1']; simp
        _ = Q1 * (Q1inv * M1 ^ m * Q1) * Q1inv := by simp [Matrix.mul_assoc]
        _ = Q1 * (c • 1) * Q1inv := by rw [hc]
        _ = c • (Q1 * Q1inv) := by simp
        _ = c • 1 := by rw [hQ1']
    -- M1 is upper triangular with diagonal entries 1 and α1*β1/γ1!
    have hM1_tri : M1 0 0 = 1 ∧ M1 1 0 = 0 ∧ M1 1 1 = α1 * β1 / γ1 := by
      refine ⟨?_, ?_, ?_⟩
      · simp [M1, M0inv, compMinf]
      · simp [M1, M0inv, compMinf]
      · simp [M1, M0inv, compMinf]; ring
    have hpow_tri : ∀ k : ℕ, (M1 ^ k) 0 0 = 1 ∧ (M1 ^ k) 1 0 = 0 ∧ (M1 ^ k) 1 1 = (α1 * β1 / γ1) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ihk.1, ihk.2.1, ihk.2.2, hM1_tri.1, hM1_tri.2.1, hM1_tri.2.2]
    have h00 := congrFun₂ hM1pow 0 0
    have h11 := congrFun₂ hM1pow 1 1
    rw [(hpow_tri m).1] at h00
    rw [(hpow_tri m).2.2] at h11
    simp at h00 h11
    have hpow1 : (α1 * β1 / γ1) ^ m = 1 := by rw [h11, ← h00]
    have hdiv_exp : α1 * β1 / γ1 = exp (2 * Real.pi * I * (((A + B - C : ℤ) : ℂ) / (D : ℂ))) := by
      rw [hα1_eq, hβ1_eq, hγ1_eq, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [hdiv_exp] at hpow1
    exact (exp_pow_eq_one_iff_dvd hDpos m (A + B - C)).mp hpow1
  -- Case split: do g₀ and ginf commute?
  by_cases hcomm : g₀ * ginf = ginf * g₀
  · -- Commuting in SO(3) → Klein four-group dihedral (D ∣ 2*C ∧ D ∣ 2*(B-A))!
    have hmul_eq : toSO3 (U0 * Uinf * (Uinf * U0).conjTranspose) = 1 := by
      have hU0Uinf : (U0 * Uinf).conjTranspose * (U0 * Uinf) = 1 := by
        rw [conjTranspose_mul]
        calc Uinf.conjTranspose * U0.conjTranspose * (U0 * Uinf)
            = Uinf.conjTranspose * (U0.conjTranspose * U0) * Uinf := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hU0u_1, Matrix.mul_one, hUinfu_1]
      have hUinfU0 : (Uinf * U0).conjTranspose * (Uinf * U0) = 1 := by
        rw [conjTranspose_mul]
        calc U0.conjTranspose * Uinf.conjTranspose * (Uinf * U0)
            = U0.conjTranspose * (Uinf.conjTranspose * Uinf) * U0 := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hUinfu_1, Matrix.mul_one, hU0u_1]
      have hUinfU0_ct : ((Uinf * U0).conjTranspose).conjTranspose * (Uinf * U0).conjTranspose = 1 := by
        rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hUinfU0
      have hginfg0 : ginf * g₀ = toSO3 (Uinf * U0) := (toSO3_mul hUinfu_1 hU0u_1).symm
      have h1' : (ginf * g₀)ᵀ * (ginf * g₀) = 1 := by
        have := toSO3_orth hUinfU0
        rwa [← hginfg0] at this
      rw [toSO3_mul hU0Uinf hUinfU0_ct]
      have hct : toSO3 (Uinf * U0).conjTranspose = (ginf * g₀)ᵀ := by
        calc toSO3 (Uinf * U0).conjTranspose
            = toSO3 (Uinf * U0).conjTranspose * ((ginf * g₀) * (ginf * g₀)ᵀ) := by
                rw [mul_eq_one_comm.mp h1', Matrix.mul_one]
          _ = (toSO3 (Uinf * U0).conjTranspose * toSO3 (Uinf * U0)) * (ginf * g₀)ᵀ := by
                rw [hginfg0, ← Matrix.mul_assoc]
          _ = (ginf * g₀)ᵀ := by
                rw [← toSO3_mul hUinfU0_ct hUinfU0, hUinfU0, toSO3_one, Matrix.one_mul]
      rw [toSO3_mul hU0u_1 hUinfu_1, hct, hcomm, mul_eq_one_comm.mp h1']
    have hUcomm : (U0 * Uinf * (Uinf * U0).conjTranspose).conjTranspose *
        (U0 * Uinf * (Uinf * U0).conjTranspose) = 1 := by
      have hU0Uinf : (U0 * Uinf).conjTranspose * (U0 * Uinf) = 1 := by
        rw [conjTranspose_mul]
        calc Uinf.conjTranspose * U0.conjTranspose * (U0 * Uinf)
            = Uinf.conjTranspose * (U0.conjTranspose * U0) * Uinf := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hU0u_1, Matrix.mul_one, hUinfu_1]
      have hUinfU0 : (Uinf * U0).conjTranspose * (Uinf * U0) = 1 := by
        rw [conjTranspose_mul]
        calc U0.conjTranspose * Uinf.conjTranspose * (Uinf * U0)
            = U0.conjTranspose * (Uinf.conjTranspose * Uinf) * U0 := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hUinfu_1, Matrix.mul_one, hU0u_1]
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      calc (Uinf * U0) * (U0 * Uinf).conjTranspose * ((U0 * Uinf) * (Uinf * U0).conjTranspose)
          = (Uinf * U0) * ((U0 * Uinf).conjTranspose * (U0 * Uinf)) * (Uinf * U0).conjTranspose := by
              simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU0Uinf, Matrix.mul_one, mul_eq_one_comm.mp hUinfU0]
    obtain ⟨c, hc⟩ := (toSO3_eq_one_iff hUcomm).mp hmul_eq
    have hrel : U0 * Uinf = c • (Uinf * U0) := by
      have hUinfU0 : (Uinf * U0).conjTranspose * (Uinf * U0) = 1 := by
        rw [conjTranspose_mul]
        calc U0.conjTranspose * Uinf.conjTranspose * (Uinf * U0)
            = U0.conjTranspose * (Uinf.conjTranspose * Uinf) * U0 := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hUinfu_1, Matrix.mul_one, hU0u_1]
      calc U0 * Uinf = (U0 * Uinf) * ((Uinf * U0).conjTranspose * (Uinf * U0)) := by
            rw [hUinfU0, Matrix.mul_one]
        _ = (U0 * Uinf * (Uinf * U0).conjTranspose) * (Uinf * U0) := by simp [Matrix.mul_assoc]
        _ = c • (Uinf * U0) := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
    -- Compare entries of U0 * Uinf = c • (Uinf * U0)
    obtain ⟨hα1_ne1, hβ1_ne1, hγ1_ne1, hαγ1, hβγ1, _, _, _, _⟩ :=
      rho_real_pos hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2.1 hr1.2.2.2.2.2.1
        hr1.2.2.2.2.2.2.1 hr1.2.2.2.2.2.2.2
    have h1γ1 : 1 - γ1 ≠ 0 := sub_ne_zero.mpr hγ1_ne1.symm
    have hr1C : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1_pos.ne'
    have hUinf_01 : Uinf 0 1 ≠ 0 := by
      have h : Uinf 0 1 = -((α1 - 1) * (β1 - 1)) / ((r1 : ℂ) * (1 - γ1)) := by
        simp [Uinf, Q1inv, Q1, conjQinv, conjQ, compMinf]
        field_simp [h1γ1, hr1C]; ring
      rw [h]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hα1_ne1) (sub_ne_zero.mpr hβ1_ne1)))
        (mul_ne_zero hr1C h1γ1)
    have hUinf_10 : Uinf 1 0 ≠ 0 := by
      have h : Uinf 1 0 = (r1 : ℂ) * (α1 - γ1) * (β1 - γ1) / (1 - γ1) := by
        simp [Uinf, Q1inv, Q1, conjQinv, conjQ, compMinf]
        field_simp [h1γ1, hr1C]; ring
      rw [h]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hr1C (sub_ne_zero.mpr hαγ1)) (sub_ne_zero.mpr hβγ1)) h1γ1
    have h01 := congrFun₂ hrel 0 1
    have h10 := congrFun₂ hrel 1 0
    have h00 := congrFun₂ hrel 0 0
    have h11 := congrFun₂ hrel 1 1
    have hU0e : U0 = !![1, 0; 0, γ1] := hU0_1
    rw [hU0e] at h01 h10 h00 h11
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add, mul_zero, mul_one] at h01 h10 h00 h11
    have hcγ1 : c * γ1 = 1 := mul_right_cancel₀ hUinf_01 (by linear_combination -h01)
    have hcγ2 : c = γ1 := mul_right_cancel₀ hUinf_10 (by linear_combination -h10)
    have hγsq : γ1 ^ 2 = 1 := by
      calc γ1 ^ 2 = γ1 * γ1 := sq γ1
        _ = c * γ1 := by rw [← hcγ2]
        _ = 1 := hcγ1
    have hγneg : γ1 = -1 := by
      have hfac : (γ1 - 1) * (γ1 + 1) = 0 := by linear_combination hγsq
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hγ1_ne1))
    have hc_neg : c = -1 := hcγ2.trans hγneg
    rw [hc_neg] at h00 h11
    have hU00 : Uinf 0 0 = 0 := by linear_combination h00 / 2
    have hU11 : Uinf 1 1 = 0 := by
      have hγ1_ne0 : γ1 ≠ 0 := Complex.exp_ne_zero _
      apply mul_left_cancel₀ hγ1_ne0; linear_combination h11 / 2
    have htr0 : α1 + β1 = 0 := by
      have htr : Uinf.trace = (compMinf α1 β1).trace := by
        dsimp only [Uinf]
        rw [Matrix.trace_mul_cycle, hQ1', Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hU00, hU11, add_zero,
        compMinf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_add] at htr
      exact htr.symm
    have hβ_neg : β1 = -α1 := eq_neg_of_add_eq_zero_right htr0
    have hβα2 : (β1 / α1) ^ 2 = 1 := by
      rw [hβ_neg, neg_div, div_self (Complex.exp_ne_zero _)]; norm_num
    left
    refine ⟨?_, ?_⟩
    · rw [hγ1_eq] at hγsq; exact (exp_pow_eq_one_iff_dvd hDpos 2 C).mp hγsq
    · have hdiv_exp : β1 / α1 = exp (2 * Real.pi * I * (((B - A : ℤ) : ℂ) / (D : ℂ))) := by
        rw [hα1_eq, hβ1_eq, ← Complex.exp_sub]; congr 1; push_cast; ring
      rw [hdiv_exp] at hβα2
      exact (exp_pow_eq_one_iff_dvd hDpos 2 (B - A)).mp hβα2
  · -- Non-commuting in SO(3) → apply finite_SO3_dichotomy!
    rcases finite_SO3_dichotomy G hG1 hGmul hGinv hGSO3 hg₀ hginf hcomm with
      ⟨h0, hi⟩ | ⟨h0, h1'⟩ | ⟨hi, h1'⟩ | hplat
    · exact Or.inl ⟨hdvd_C 2 h0, hdvd_BA 2 hi⟩
    · exact Or.inr (Or.inl ⟨hdvd_C 2 h0, hdvd_ABC 2 h1'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hdvd_BA 2 hi, hdvd_ABC 2 h1'⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
      · obtain ⟨m, hm1, hm5, hgm⟩ := hplat g₀ hg₀
        exact ⟨m, hm1, hm5, hdvd_C m hgm⟩
      · obtain ⟨m, hm1, hm5, hgm⟩ := hplat ginf hginf
        exact ⟨m, hm1, hm5, hdvd_BA m hgm⟩
      · obtain ⟨m, hm1, hm5, hgm⟩ := hplat (g₀ᵀ * ginf) (hGmul _ (hGinv g₀ hg₀) _ hginf)
        exact ⟨m, hm1, hm5, hdvd_ABC m hgm⟩

end D02Interlace
