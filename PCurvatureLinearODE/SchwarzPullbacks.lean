/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.HypergeomClosure
import PCurvatureLinearODE.KleinTetra
import PCurvatureLinearODE.KleinOcta
import PCurvatureLinearODE.KleinIcosa

/-!
All 14 non-dihedral Schwarz algebraicity classes derived from the three
Klein coverings (`tetra`, `octa`, `icosa`) via the three explicit rational
pullbacks `R3` (deg 3), `R4` (deg 4), `R7` (deg 7), the degree-2 quadratic
pullback `R2`, Kummer symmetries, and Gauss contiguous integer shifts.
-/
noncomputable section
namespace D02Gauss
open Polynomial D02Klein

structure IrredAlg (a b c : ℚ) : Prop where
  alg : AllHypergeomAlg a b c
  ha : ∀ n : ℤ, a ≠ n
  hb : ∀ n : ℤ, b ≠ n
  hca : ∀ n : ℤ, c - a ≠ n
  hcb : ∀ n : ℤ, c - b ≠ n

lemma rat_not_int_between {q : ℚ} (k : ℤ) (h1 : (k : ℚ) < q) (h2 : q < (k : ℚ) + 1) :
    ∀ n : ℤ, q ≠ n := by
  intro n he; rw [he] at h1 h2
  have h1' : k < n := by exact_mod_cast h1
  have h2' : n < k + 1 := by exact_mod_cast h2
  omega

theorem shift_from {a b c a' b' c' : ℚ} (h : IrredAlg a' b' c')
    (m n k : ℤ) (hm : a + m = a') (hn : b + n = b') (hk : c + k = c') :
    AllHypergeomAlg a b c :=
  shift_int
    (fun z e => h.ha (z + m) (by push_cast; linarith))
    (fun z e => h.hb (z + n) (by push_cast; linarith))
    (fun z e => h.hca (z + (k - m)) (by push_cast; linarith))
    (fun z e => h.hcb (z + (k - n)) (by push_cast; linarith))
    m n k (by rw [hm, hn, hk]; exact h.alg)

private lemma rat_poly_ne_zero_at {F : Type} [Field F] [CharZero F]
    (D : Derivation ℤ F F) {x : F} (hx : D x = 1) (p : ℚ[X]) (a : ℚ) (ha : p.eval a ≠ 0) :
    aeval x p ≠ 0 :=
  aeval_rat_ne_zero D hx p (fun e => ha (by rw [e, eval_zero]))

private lemma D_pow {F : Type} [Field F] [CharZero F] (D : Derivation ℤ F F) (u : F) (n : ℕ) :
    D (u ^ n) = (n : F) * u ^ (n - 1) * D u := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring

private lemma D_const_mul {F : Type} [Field F] (D : Derivation ℤ F F) {c : F}
    (hc : D c = 0) (u : F) : D (c * u) = c * D u := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero]

/-! ### The Three Klein Base Roots -/

theorem alg_tetra1 : AllHypergeomAlg (-1 / 12) (1 / 4) (1 / 2) := by
  have h := D02Gauss.Cover.allHypergeomAlg D02Klein.tetra
  dsimp [D02Klein.tetra] at h
  norm_num at h
  convert h using 1; norm_num

theorem alg_octa1 : AllHypergeomAlg (-1 / 24) (7 / 24) (1 / 2) := by
  have h := D02Gauss.Cover.allHypergeomAlg D02Klein.octa
  dsimp [D02Klein.octa] at h
  norm_num at h
  convert h using 1; norm_num

theorem alg_icosa1 : AllHypergeomAlg (-1 / 60) (11 / 60) (1 / 2) := by
  have h := D02Gauss.Cover.allHypergeomAlg D02Klein.icosa
  dsimp [D02Klein.icosa] at h
  norm_num at h
  convert h using 1; norm_num

/-! ### Derived Icosahedral Roots via R4 (deg 4), R3 (deg 3), R7 (deg 7) -/

private lemma alg_icosa1_ref : AllHypergeomAlg (-1 / 60) (11 / 60) (2 / 3) := by
  apply reflect_one_sub
  convert alg_icosa1 using 1; norm_num

private lemma alg_icosa1_inv : AllHypergeomAlg (-1 / 60) (29 / 60) (4 / 5) := by
  apply invert_x
  convert alg_icosa1 using 1 <;> norm_num

private lemma alg_icosa1_r7src : AllHypergeomAlg (-1 / 60) (19 / 60) (4 / 5) := by
  apply invert_x
  convert alg_icosa1_ref using 1 <;> norm_num

/-- Degree-4 pullback `z = x(x+8)^3 / (64(x-1)^3)` giving `(1/3, 1/5, 2/5)`. -/
theorem alg_icosa4 : AllHypergeomAlg (-1 / 15) (2 / 15) (2 / 3) := by
  apply pullback_hypergeom alg_icosa1_ref
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  have hxm1 : x - 1 ≠ 0 := fun e => hx1 (by linear_combination -e)
  have hx8 : x + 8 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (X + C 8) 0 (by norm_num)
    simpa [map_add, aeval_X, aeval_C] using h
  have hq : x ^ 2 - 20 * x - 8 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (X ^ 2 - C 20 * X - C 8) 0 (by norm_num)
    simpa [map_sub, map_mul, map_pow, aeval_X, aeval_C] using h
  let z : F := x * (x + 8) ^ 3 / (64 * (x - 1) ^ 3)
  let dz : F := (x + 8) ^ 2 * (x ^ 2 - 20 * x - 8) / (64 * (x - 1) ^ 4)
  let ddz : F := ((2 * (x + 8) * (x ^ 2 - 20 * x - 8) + (x + 8) ^ 2 * (2 * x - 20)) * (x - 1) -
      4 * ((x + 8) ^ 2 * (x ^ 2 - 20 * x - 8))) / (64 * (x - 1) ^ 5)
  let g : F := 1 / (20 * (x - 1))
  let dg : F := -1 / (20 * (x - 1) ^ 2)
  have hden1 : 64 * (x - 1) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hxm1)
  have hden2 : 64 * (x - 1) ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hxm1)
  have hdz0 : dz ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hx8) hq) hden2
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hx0 (pow_ne_zero 3 hx8)) hden1
  have hz1_eq : 1 - z = -(x ^ 2 - 20 * x - 8) ^ 2 / (64 * (x - 1) ^ 3) := by
    unfold z; field_simp [hden1]; ring
  have hz1 : 1 - z ≠ 0 := by
    rw [hz1_eq]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hq)) hden1
  have hDx8 : D (x + 8) = 1 := by rw [map_add, hx, D_ofNat D 8, add_zero]
  have hDxm1 : D (x - 1) = 1 := by rw [map_sub, hx, Derivation.map_one_eq_zero, sub_zero]
  have hDq : D (x ^ 2 - 20 * x - 8) = 2 * x - 20 := by
    rw [map_sub, map_sub, D_pow, D_const_mul D (D_ofNat D 20), D_ofNat D 8, hx]
    norm_num
  have hDz : D z = dz := by
    unfold z dz
    rw [D_div D hden1]
    have hn : D (x * (x + 8) ^ 3) = (x + 8) ^ 2 * (4 * x + 8) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hx, D_pow, hDx8]; norm_num; all_goals ring
    have hd : D (64 * (x - 1) ^ 3) = 192 * (x - 1) ^ 2 := by
      rw [D_const_mul D (D_ofNat D 64), D_pow, hDxm1]; norm_num; all_goals ring
    rw [hn, hd]
    have hden1sq : (64 * (x - 1) ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
    field_simp [hden1sq, hden2]; all_goals ring
  have hDdz : D dz = ddz := by
    unfold dz ddz
    rw [D_div D hden2]
    have hn : D ((x + 8) ^ 2 * (x ^ 2 - 20 * x - 8)) =
        2 * (x + 8) * (x ^ 2 - 20 * x - 8) + (x + 8) ^ 2 * (2 * x - 20) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_pow, hDx8, hDq]; norm_num; all_goals ring
    have hd : D (64 * (x - 1) ^ 4) = 256 * (x - 1) ^ 3 := by
      rw [D_const_mul D (D_ofNat D 64), D_pow, hDxm1]; norm_num; all_goals ring
    rw [hn, hd]
    have hden2sq : (64 * (x - 1) ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 hden2
    have hden5 : 64 * (x - 1) ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hxm1)
    field_simp [hden2sq, hden5]; all_goals ring
  have hDg : D g = dg := by
    unfold g dg
    have h20 : 20 * (x - 1) ≠ 0 := mul_ne_zero (by norm_num) hxm1
    rw [D_div D h20, Derivation.map_one_eq_zero, D_const_mul D (D_ofNat D 20), hDxm1]
    have h20sq : (20 * (x - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 h20
    have h20_2 : 20 * (x - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hxm1)
    field_simp [h20sq, h20_2]; all_goals ring
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D hxm1 (hxa.sub isAlgebraic_one) (1 / 20)
  have hDw : D w = g * w := by
    rw [hDxm1, mul_one] at hdw
    unfold g
    push_cast at hdw
    have h20 : 20 * (x - 1) ≠ 0 := mul_ne_zero (by norm_num) hxm1
    apply mul_left_cancel₀ h20
    field_simp [h20]
    linear_combination 20 * hdw
  refine ⟨z, dz, ddz, g, dg, w, ?_, ?_, hdz0, hz0, hz1, hDz, hDdz, hDg, hw0, hwa, hDw, ?_, ?_⟩
  · exact alg_div hden1 (hxa.mul ((hxa.add (alg_nat 8)).pow 3))
      ((alg_nat 64).mul ((hxa.sub isAlgebraic_one).pow 3))
  · exact alg_div hden2 (((hxa.add (alg_nat 8)).pow 2).mul
      (((hxa.pow 2).sub ((alg_nat 20).mul hxa)).sub (alg_nat 8)))
      ((alg_nat 64).mul ((hxa.sub isAlgebraic_one).pow 4))
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g
    field_simp [hxm1]
    ring
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g dg
    field_simp [hxm1]
    ring

/-- Degree-3 pullback `z = 27 x^2 (x - 1) / (9 x - 8)^2` giving `(1/2, 1/5, 2/5)`. -/
theorem alg_icosa3 : AllHypergeomAlg (-1 / 20) (9 / 20) (3 / 5) := by
  apply pullback_hypergeom alg_icosa1_inv
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  have hxm1 : x - 1 ≠ 0 := fun e => hx1 (by linear_combination -e)
  have h98 : 9 * x - 8 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (C 9 * X - C 8) 0 (by norm_num)
    simpa [map_sub, map_mul, aeval_X, aeval_C] using h
  have h34 : 3 * x - 4 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (C 3 * X - C 4) 0 (by norm_num)
    simpa [map_sub, map_mul, aeval_X, aeval_C] using h
  let z : F := 27 * x ^ 2 * (x - 1) / (9 * x - 8) ^ 2
  let dz : F := 27 * x * (3 * x - 4) ^ 2 / (9 * x - 8) ^ 3
  let ddz : F := ((27 * (3 * x - 4) ^ 2 + 162 * x * (3 * x - 4)) * (9 * x - 8) -
      27 * (27 * x * (3 * x - 4) ^ 2)) / (9 * x - 8) ^ 4
  let g : F := 3 / (10 * (9 * x - 8))
  let dg : F := -27 / (10 * (9 * x - 8) ^ 2)
  have hden2 : (9 * x - 8) ^ 2 ≠ 0 := pow_ne_zero 2 h98
  have hden3 : (9 * x - 8) ^ 3 ≠ 0 := pow_ne_zero 3 h98
  have hden4 : (9 * x - 8) ^ 4 ≠ 0 := pow_ne_zero 4 h98
  have hdz0 : dz ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) (pow_ne_zero 2 h34)) hden3
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)) hxm1) hden2
  have hz1_eq : 1 - z = -(3 * x - 4) ^ 3 / (9 * x - 8) ^ 2 := by
    unfold z
    apply mul_left_cancel₀ hden2
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hden2, mul_div_cancel₀ _ hden2]
    ring
  have hz1 : 1 - z ≠ 0 := by
    rw [hz1_eq]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 h34)) hden2
  have hDxm1 : D (x - 1) = 1 := by rw [map_sub, hx, Derivation.map_one_eq_zero, sub_zero]
  have hD98 : D (9 * x - 8) = 9 := by
    rw [map_sub, D_const_mul D (D_ofNat D 9), D_ofNat D 8, hx]; ring
  have hD34 : D (3 * x - 4) = 3 := by
    rw [map_sub, D_const_mul D (D_ofNat D 3), D_ofNat D 4, hx]; ring
  have hDz : D z = dz := by
    unfold z dz
    rw [D_div D hden2]
    have hn : D (27 * x ^ 2 * (x - 1)) = 27 * (3 * x ^ 2 - 2 * x) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_const_mul D (D_ofNat D 27),
        D_pow, hx, hDxm1]; norm_num; all_goals ring
    have hd : D ((9 * x - 8) ^ 2) = 18 * (9 * x - 8) := by
      rw [D_pow, hD98]; norm_num; all_goals ring
    rw [hn, hd]
    have hden2sq : ((9 * x - 8) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden2
    field_simp [hden2sq, hden3]; all_goals ring
  have hDdz : D dz = ddz := by
    unfold dz ddz
    rw [D_div D hden3]
    have hn : D (27 * x * (3 * x - 4) ^ 2) = 27 * (3 * x - 4) ^ 2 + 162 * x * (3 * x - 4) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_const_mul D (D_ofNat D 27),
        hx, D_pow, hD34]; norm_num; all_goals ring
    have hd : D ((9 * x - 8) ^ 3) = 27 * (9 * x - 8) ^ 2 := by
      rw [D_pow, hD98]; norm_num; all_goals ring
    rw [hn, hd]
    have hden3sq : ((9 * x - 8) ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden3
    field_simp [hden3sq, hden4]; all_goals ring
  have hDg : D g = dg := by
    unfold g dg
    have h10 : 10 * (9 * x - 8) ≠ 0 := mul_ne_zero (by norm_num) h98
    rw [D_div D h10, D_ofNat D 3, D_const_mul D (D_ofNat D 10), hD98]
    have h10sq : (10 * (9 * x - 8)) ^ 2 ≠ 0 := pow_ne_zero 2 h10
    have h10_2 : 10 * (9 * x - 8) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hden2
    field_simp [h10sq, h10_2]; all_goals ring
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D h98
    (((alg_nat 9).mul hxa).sub (alg_nat 8)) (1 / 30)
  have hDw : D w = g * w := by
    rw [hD98] at hdw
    unfold g
    push_cast at hdw
    have h10 : 10 * (9 * x - 8) ≠ 0 := mul_ne_zero (by norm_num) h98
    apply mul_left_cancel₀ h10
    field_simp [h10]
    linear_combination 10 * hdw
  refine ⟨z, dz, ddz, g, dg, w, ?_, ?_, hdz0, hz0, hz1, hDz, hDdz, hDg, hw0, hwa, hDw, ?_, ?_⟩
  · exact alg_div hden2 (((alg_nat 27).mul (hxa.pow 2)).mul (hxa.sub isAlgebraic_one))
      ((((alg_nat 9).mul hxa).sub (alg_nat 8)).pow 2)
  · exact alg_div hden3 (((alg_nat 27).mul hxa).mul ((((alg_nat 3).mul hxa).sub (alg_nat 4)).pow 2))
      ((((alg_nat 9).mul hxa).sub (alg_nat 8)).pow 3)
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g
    generalize hQ : (9 * x - 8 : F) = Q at h98 ⊢
    field_simp [h98]
    rw [← hQ]
    ring
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g dg
    generalize hQ : (9 * x - 8 : F) = Q at h98 ⊢
    field_simp [h98]
    rw [← hQ]
    ring

set_option maxHeartbeats 1600000 in
/-- Degree-7 pullback `z = -x^2 (64 x - 189)^5 / (3584 x^2 + 2457 x - 2916)^3`
giving the Galois-conjugate icosahedral root `(1/2, 1/3, 2/5)`. -/
theorem alg_icosa2 : AllHypergeomAlg (-7 / 60) (13 / 60) (3 / 5) := by
  apply pullback_hypergeom alg_icosa1_r7src
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  have h64 : 64 * x - 189 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (C 64 * X - C 189) 0 (by norm_num)
    simpa [map_sub, map_mul, aeval_X, aeval_C] using h
  let P : F := 3584 * x ^ 2 + 2457 * x - 2916
  let dP : F := 7168 * x + 2457
  have hP0 : P ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx (C 3584 * X ^ 2 + C 2457 * X - C 2916) 0 (by norm_num)
    simpa [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using h
  let z : F := -(x ^ 2 * (64 * x - 189) ^ 5) / P ^ 3
  let M : F := (448 * x - 378) * P - 3 * x * (64 * x - 189) * dP
  let N1 : F := -x * (64 * x - 189) ^ 4 * M
  let dz : F := N1 / P ^ 4
  have hM_ne : M ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx
      ((C 448 * X - C 378) * (C 3584 * X ^ 2 + C 2457 * X - C 2916) -
        C 3 * X * (C 64 * X - C 189) * (C 7168 * X + C 2457)) 0 (by norm_num)
    simpa [M, P, dP, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using h
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0
  have hP3 : P ^ 3 ≠ 0 := pow_ne_zero 3 hP0
  have hP4 : P ^ 4 ≠ 0 := pow_ne_zero 4 hP0
  have hP5 : P ^ 5 ≠ 0 := pow_ne_zero 5 hP0
  have hdz0 : dz ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx0) (pow_ne_zero 4 h64)) hM_ne) hP4
  have hz0 : z ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 5 h64))) hP3
  have hz1_num : P ^ 3 + x ^ 2 * (64 * x - 189) ^ 5 ≠ 0 := by
    have h := rat_poly_ne_zero_at D hx
      ((C 3584 * X ^ 2 + C 2457 * X - C 2916) ^ 3 + X ^ 2 * (C 64 * X - C 189) ^ 5) 0 (by norm_num)
    simpa [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using h
  have hz1_eq : 1 - z = (P ^ 3 + x ^ 2 * (64 * x - 189) ^ 5) / P ^ 3 := by
    unfold z; field_simp [hP3]; ring
  have hz1 : 1 - z ≠ 0 := by rw [hz1_eq]; exact div_ne_zero hz1_num hP3
  have hD64 : D (64 * x - 189) = 64 := by
    rw [map_sub, D_const_mul D (D_ofNat D 64), D_ofNat D 189, hx]; ring
  have hDP : D P = dP := by
    dsimp only [P, dP]
    rw [map_sub, map_add, D_const_mul D (D_ofNat D 3584), D_pow,
      D_const_mul D (D_ofNat D 2457), D_ofNat D 2916, hx]
    norm_num; ring
  have hDdP : D dP = 7168 := by
    dsimp only [dP]
    rw [map_add, D_const_mul D (D_ofNat D 7168), D_ofNat D 2457, hx]; ring
  let dM : F := 448 * P + (448 * x - 378) * dP -
    (3 * (64 * x - 189) * dP + 192 * x * dP + 3 * x * (64 * x - 189) * 7168)
  have hDM : D M = dM := by
    dsimp only [M, dM]
    have h448 : D (448 * x - 378) = 448 := by
      rw [map_sub, D_const_mul D (D_ofNat D 448), D_ofNat D 378, hx]; ring
    have h3x : D (3 * x) = 3 := by rw [D_const_mul D (D_ofNat D 3), hx, mul_one]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      h448, hDP, h3x, hD64, hDdP]
    ring
  let dN1 : F := -(64 * x - 189) ^ 4 * M - 256 * x * (64 * x - 189) ^ 3 * M -
    x * (64 * x - 189) ^ 4 * dM
  let ddz : F := (dN1 * P - 4 * N1 * dP) / P ^ 5
  let g : F := dP / (20 * P)
  let dg : F := (7168 * P - dP ^ 2) / (20 * P ^ 2)
  have hDz : D z = dz := by
    unfold z dz N1 M
    rw [D_div D hP3]
    have hn : D (-(x ^ 2 * (64 * x - 189) ^ 5)) = -x * (64 * x - 189) ^ 4 * (448 * x - 378) := by
      rw [map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_pow, D_pow, hx, hD64]
      norm_num; ring
    have hd : D (P ^ 3) = 3 * P ^ 2 * dP := by rw [D_pow, hDP]; norm_num; all_goals ring
    rw [hn, hd]
    have hP3sq : (P ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 hP3
    field_simp [hP3sq, hP4]; all_goals ring
  have hDdz : D dz = ddz := by
    unfold dz ddz
    rw [D_div D hP4]
    have hn : D N1 = dN1 := by
      dsimp only [N1, dN1]
      rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_neg, hx, D_pow, hD64, hDM]
      norm_num; all_goals ring
    have hd : D (P ^ 4) = 4 * P ^ 3 * dP := by rw [D_pow, hDP]; norm_num; all_goals ring
    rw [hn, hd]
    have hP4sq : (P ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 hP4
    field_simp [hP4sq, hP5]; all_goals ring
  have hDg : D g = dg := by
    unfold g dg
    have h20P : 20 * P ≠ 0 := mul_ne_zero (by norm_num) hP0
    rw [D_div D h20P, hDdP, D_const_mul D (D_ofNat D 20), hDP]
    have h20Psq : (20 * P) ^ 2 ≠ 0 := pow_ne_zero 2 h20P
    have h20P2 : 20 * P ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hP2
    field_simp [h20Psq, h20P2]; all_goals ring
  have hPa : IsAlgebraic R P :=
    (((alg_nat 3584).mul (hxa.pow 2)).add ((alg_nat 2457).mul hxa)).sub (alg_nat 2916)
  have hdPa : IsAlgebraic R dP := ((alg_nat 7168).mul hxa).add (alg_nat 2457)
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D hP0 hPa (1 / 20)
  have hDw : D w = g * w := by
    rw [hDP] at hdw
    unfold g
    push_cast at hdw
    have h20P : 20 * P ≠ 0 := mul_ne_zero (by norm_num) hP0
    apply mul_left_cancel₀ h20P
    field_simp [h20P]
    linear_combination 20 * hdw
  have hN1a : IsAlgebraic R N1 := by
    dsimp only [N1, M]
    exact ((hxa.neg.mul ((((alg_nat 64).mul hxa).sub (alg_nat 189)).pow 4)).mul
      (((((alg_nat 448).mul hxa).sub (alg_nat 378)).mul hPa).sub
        ((((alg_nat 3).mul hxa).mul (((alg_nat 64).mul hxa).sub (alg_nat 189))).mul hdPa)))
  refine ⟨z, dz, ddz, g, dg, w, ?_, ?_, hdz0, hz0, hz1, hDz, hDdz, hDg, hw0, hwa, hDw, ?_, ?_⟩
  · exact alg_div hP3 ((hxa.pow 2).mul ((((alg_nat 64).mul hxa).sub (alg_nat 189)).pow 5)).neg (hPa.pow 3)
  · exact alg_div hP4 hN1a (hPa.pow 4)
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g
    field_simp [hP0]
    dsimp only [dN1, N1, dM, M, P, dP]
    ring
  · push_cast
    field_simp [hdz0, hz0, hz1, hx0, hx1]
    rw [hz1_eq]
    unfold z dz ddz g dg
    field_simp [hP0]
    dsimp only [dN1, N1, dM, M, P, dP]
    ring

/-! ### Irreducible Root Bundles (6 Base Roots + 8 Degree-2 Orbits) -/

private lemma irred_tetra1 : IrredAlg (-1 / 12) (1 / 4) (1 / 2) :=
  ⟨alg_tetra1, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma irred_octa1 : IrredAlg (-1 / 24) (7 / 24) (1 / 2) :=
  ⟨alg_octa1, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma irred_icosa1 : IrredAlg (-1 / 60) (11 / 60) (1 / 2) :=
  ⟨alg_icosa1, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma irred_icosa2 : IrredAlg (-7 / 60) (13 / 60) (3 / 5) :=
  ⟨alg_icosa2, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma irred_icosa3 : IrredAlg (-1 / 20) (9 / 20) (3 / 5) :=
  ⟨alg_icosa3, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma irred_icosa4 : IrredAlg (-1 / 15) (2 / 15) (2 / 3) :=
  ⟨alg_icosa4, rat_not_int_between (-1) (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 0 (by norm_num) (by norm_num)⟩

private lemma alg_tetra2_R2 : AllHypergeomAlg (1 / 6) (3 / 2) (4 / 3) := by
  have h : AllHypergeomAlg (1 / 12) (3 / 4) (1 / 12 + 3 / 4 + 1 / 2) := by
    norm_num
    apply reflect_one_sub; apply gauge_zero; apply gauge_one
    exact shift_from irred_tetra1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_octa2_R2 : AllHypergeomAlg (1 / 12) (17 / 12) (5 / 4) := by
  have h : AllHypergeomAlg (1 / 24) (17 / 24) (1 / 24 + 17 / 24 + 1 / 2) := by
    norm_num
    apply reflect_one_sub; apply gauge_zero; apply gauge_one
    exact shift_from irred_octa1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa5_R2 : AllHypergeomAlg (1 / 30) (41 / 30) (6 / 5) := by
  have h : AllHypergeomAlg (1 / 60) (41 / 60) (1 / 60 + 41 / 60 + 1 / 2) := by
    norm_num
    apply symm_ab; apply invert_x; apply gauge_one; apply reflect_one_sub
    exact shift_from irred_icosa1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa6_R2 : AllHypergeomAlg (1 / 30) (49 / 30) (4 / 3) := by
  have h : AllHypergeomAlg (1 / 60) (49 / 60) (1 / 60 + 49 / 60 + 1 / 2) := by
    norm_num
    apply reflect_one_sub; apply gauge_zero; apply gauge_one
    exact shift_from irred_icosa1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa7_R2 : AllHypergeomAlg (7 / 30) (43 / 30) (4 / 3) := by
  have h : AllHypergeomAlg (7 / 60) (43 / 60) (7 / 60 + 43 / 60 + 1 / 2) := by
    norm_num
    apply symm_ab; apply invert_x; apply gauge_one
    exact shift_from irred_icosa2 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa8_R2 : AllHypergeomAlg (7 / 30) (47 / 30) (7 / 5) := by
  have h : AllHypergeomAlg (7 / 60) (47 / 60) (7 / 60 + 47 / 60 + 1 / 2) := by
    norm_num
    apply gauge_zero; apply gauge_one
    exact shift_from irred_icosa2 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa9_R2 : AllHypergeomAlg (1 / 10) (13 / 10) (6 / 5) := by
  have h : AllHypergeomAlg (1 / 20) (13 / 20) (1 / 20 + 13 / 20 + 1 / 2) := by
    norm_num
    apply symm_ab; apply reflect_one_sub; apply invert_x; apply gauge_one
    exact shift_from irred_icosa3 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma alg_icosa10_R2 : AllHypergeomAlg (1 / 10) (17 / 10) (7 / 5) := by
  have h : AllHypergeomAlg (1 / 20) (17 / 20) (1 / 20 + 17 / 20 + 1 / 2) := by
    norm_num
    apply symm_ab; apply reflect_one_sub; apply invert_x; apply gauge_one; apply reflect_one_sub
    exact shift_from irred_icosa3 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num)
  convert pullback_R2 h using 1 <;> norm_num

private lemma irred_tetra2 : IrredAlg (1 / 6) (3 / 2) (4 / 3) :=
  ⟨alg_tetra2_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_octa2 : IrredAlg (1 / 12) (17 / 12) (5 / 4) :=
  ⟨alg_octa2_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa5 : IrredAlg (1 / 30) (41 / 30) (6 / 5) :=
  ⟨alg_icosa5_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa6 : IrredAlg (1 / 30) (49 / 30) (4 / 3) :=
  ⟨alg_icosa6_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa7 : IrredAlg (7 / 30) (43 / 30) (4 / 3) :=
  ⟨alg_icosa7_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa8 : IrredAlg (7 / 30) (47 / 30) (7 / 5) :=
  ⟨alg_icosa8_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa9 : IrredAlg (1 / 10) (13 / 10) (6 / 5) :=
  ⟨alg_icosa9_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

private lemma irred_icosa10 : IrredAlg (1 / 10) (17 / 10) (7 / 5) :=
  ⟨alg_icosa10_R2, rat_not_int_between 0 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between 1 (by norm_num) (by norm_num),
    rat_not_int_between (-1) (by norm_num) (by norm_num)⟩

/-! ### All 14 Canonical Normalized Schwarz Representatives -/

theorem alg_canon01 : AllHypergeomAlg (5 / 12) (11 / 12) (2 / 3) := by
  apply symm_ab; apply invert_x
  exact shift_from irred_tetra1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon02 : AllHypergeomAlg (1 / 2) (5 / 6) (2 / 3) := by
  apply gauge_one; apply invert_x
  exact shift_from irred_tetra2 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon03 : AllHypergeomAlg (11 / 24) (23 / 24) (3 / 4) := by
  apply symm_ab; apply reflect_one_sub; apply invert_x
  exact shift_from irred_octa1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon04 : AllHypergeomAlg (7 / 12) (11 / 12) (3 / 4) := by
  apply symm_ab; apply gauge_zero; apply gauge_one
  exact shift_from irred_octa2 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon05 : AllHypergeomAlg (29 / 60) (59 / 60) (4 / 5) := by
  apply symm_ab; apply invert_x
  exact shift_from irred_icosa1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon06 : AllHypergeomAlg (23 / 60) (53 / 60) (2 / 3) := by
  apply symm_ab; apply invert_x; apply reflect_one_sub
  exact shift_from irred_icosa2 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon07 : AllHypergeomAlg (9 / 20) (19 / 20) (4 / 5) := by
  apply symm_ab; apply reflect_one_sub
  exact shift_from irred_icosa3 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon08 : AllHypergeomAlg (17 / 30) (9 / 10) (4 / 5) := by
  apply gauge_one; apply invert_x
  exact shift_from irred_icosa7 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon09 : AllHypergeomAlg (29 / 30) (11 / 30) (2 / 3) := by
  apply gauge_zero; apply gauge_one
  exact shift_from irred_icosa6 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon10 : AllHypergeomAlg (19 / 30) (29 / 30) (4 / 5) := by
  apply symm_ab; apply gauge_zero; apply gauge_one
  exact shift_from irred_icosa5 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon11 : AllHypergeomAlg (8 / 15) (14 / 15) (4 / 5) := by
  apply symm_ab; apply invert_x; apply reflect_one_sub
  exact shift_from irred_icosa4 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon12 : AllHypergeomAlg (13 / 30) (5 / 6) (2 / 3) := by
  apply gauge_one; apply invert_x
  exact shift_from irred_icosa8 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon13 : AllHypergeomAlg (7 / 10) (9 / 10) (4 / 5) := by
  apply gauge_one; apply invert_x
  exact shift_from irred_icosa9 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem alg_canon14 : AllHypergeomAlg (9 / 10) (3 / 10) (3 / 5) := by
  apply gauge_zero; apply gauge_one
  exact shift_from irred_icosa10 0 1 0 (by norm_num) (by norm_num) (by norm_num)

end D02Gauss
#print axioms D02Gauss.alg_tetra1
#print axioms D02Gauss.alg_octa1
#print axioms D02Gauss.alg_icosa1
#print axioms D02Gauss.alg_icosa2
#print axioms D02Gauss.alg_icosa3
#print axioms D02Gauss.alg_icosa4
#print axioms D02Gauss.alg_canon01
#print axioms D02Gauss.alg_canon02
#print axioms D02Gauss.alg_canon03
#print axioms D02Gauss.alg_canon04
#print axioms D02Gauss.alg_canon05
#print axioms D02Gauss.alg_canon06
#print axioms D02Gauss.alg_canon07
#print axioms D02Gauss.alg_canon08
#print axioms D02Gauss.alg_canon09
#print axioms D02Gauss.alg_canon10
#print axioms D02Gauss.alg_canon11
#print axioms D02Gauss.alg_canon12
#print axioms D02Gauss.alg_canon13
#print axioms D02Gauss.alg_canon14
