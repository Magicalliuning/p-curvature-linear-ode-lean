/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.KleinEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Algebraicity closure properties of the Gauss hypergeometric differential
equation inside an algebraically closed differential field:
Kummer symmetries, Gauss contiguous shifts, the dihedral family,
general rational pullbacks with algebraic gauge factors, and the adapter
from `D02Klein.Cover`.
-/
noncomputable section
namespace D02Gauss
open Polynomial D02Klein

def HypergeomEq {F : Type*} [Field F] (D : Derivation ℤ F F) (a b c : ℚ) (x y : F) : Prop :=
  x * (1 - x) * D (D y) + ((c : F) - ((a + b + 1 : ℚ) : F) * x) * D y -
    ((a * b : ℚ) : F) * y = 0

def AllHypergeomAlg (a b c : ℚ) : Prop :=
  ∀ (F R : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [CommRing R] [IsDomain R] [Algebra R F] [FaithfulSMul R F]
    (D : Derivation ℤ F F),
    (∀ z, D z = 0 → IsAlgebraic R z) →
    (∀ z, IsAlgebraic R z → IsAlgebraic R (D z)) →
    ∀ x y : F, IsAlgebraic R x → D x = 1 → HypergeomEq D a b c x y → IsAlgebraic R y

section Helpers

lemma alg_int {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra R F] (n : ℤ) :
    IsAlgebraic R (n : F) := by
  simpa only [map_intCast] using (isAlgebraic_algebraMap (A := F) (n : R))

lemma alg_nat {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra R F] (n : ℕ) :
    IsAlgebraic R (n : F) := by
  simpa only [map_natCast] using (isAlgebraic_algebraMap (A := F) (n : R))

lemma alg_inv {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra R F]
    {u : F} (hu0 : u ≠ 0) (hu : IsAlgebraic R u) : IsAlgebraic R u⁻¹ :=
  IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0) hu
    (by rw [mul_inv_cancel₀ hu0]; exact isAlgebraic_one)

lemma alg_div {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra R F]
    {u v : F} (hv0 : v ≠ 0) (hu : IsAlgebraic R u) (hv : IsAlgebraic R v) :
    IsAlgebraic R (u / v) := by
  rw [div_eq_mul_inv]
  exact hu.mul (alg_inv hv0 hv)

lemma alg_rat {F R : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra R F]
    (q : ℚ) : IsAlgebraic R (q : F) := by
  rw [Rat.cast_def]
  exact alg_div (Nat.cast_ne_zero.mpr q.den_ne_zero) (alg_int q.num) (alg_nat q.den)

lemma D_int {F : Type} [Field F] (D : Derivation ℤ F F) (n : ℤ) : D (n : F) = 0 := by
  have h : (n : F) = n • (1 : F) := by simp
  rw [h, map_zsmul, Derivation.map_one_eq_zero, smul_zero]

lemma D_nat {F : Type} [Field F] (D : Derivation ℤ F F) (n : ℕ) : D (n : F) = 0 := by
  simpa only [Int.cast_natCast] using D_int D (n : ℤ)

lemma D_ofNat {F : Type} [Field F] (D : Derivation ℤ F F) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : F) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D_nat D n

lemma D_inv {F : Type} [Field F] (D : Derivation ℤ F F) {u : F} (hu : u ≠ 0) :
    D u⁻¹ = -(D u) / u ^ 2 := by
  have h := congrArg D (mul_inv_cancel₀ hu)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [eq_div_iff hu2]
  have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  linear_combination u * h - D u * h1

lemma D_div {F : Type} [Field F] (D : Derivation ℤ F F) {u v : F} (hv : v ≠ 0) :
    D (u / v) = (v * D u - u * D v) / v ^ 2 := by
  rw [div_eq_mul_inv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_inv D hv]
  field_simp [hv]
  ring

lemma D_rat {F : Type} [Field F] [CharZero F] (D : Derivation ℤ F F) (q : ℚ) : D (q : F) = 0 := by
  rw [Rat.cast_def, D_div D (Nat.cast_ne_zero.mpr q.den_ne_zero), D_int, D_nat]
  simp

lemma D_zpow {F : Type} [Field F] [CharZero F] (D : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    u * D (u ^ n) = (n : F) * D u * u ^ n := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using log_power D u k
  | negSucc k =>
    rw [zpow_negSucc, D_inv D (pow_ne_zero (k + 1) hu)]
    have hp := log_power D u (k + 1)
    have hpow : u ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hu
    have hinv : u ^ (k + 1) * (u ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ hpow
    apply mul_left_cancel₀ (pow_ne_zero 2 hpow)
    have lhs : (u ^ (k + 1)) ^ 2 * (u * (-(D (u ^ (k + 1))) / (u ^ (k + 1)) ^ 2)) =
        -(u * D (u ^ (k + 1))) := by
      field_simp [hpow]
    have rhs : (u ^ (k + 1)) ^ 2 * (↑(Int.negSucc k) * D u * (u ^ (k + 1))⁻¹) =
        -((k + 1 : F) * D u * u ^ (k + 1)) := by
      push_cast
      linear_combination -((k : F) + 1) * D u * u ^ (k + 1) * hinv
    rw [lhs, rhs]
    push_cast at hp
    linear_combination -hp

lemma x_ne_zero {F : Type} [Field F] (D : Derivation ℤ F F) {x : F} (hx : D x = 1) : x ≠ 0 := by
  intro e; rw [e, map_zero] at hx; exact zero_ne_one hx

lemma one_sub_x_ne_zero {F : Type} [Field F] (D : Derivation ℤ F F) {x : F} (hx : D x = 1) :
    1 - x ≠ 0 := by
  intro e
  have h := congrArg D e
  simp [hx] at h

lemma D_aeval_rat {F : Type} [Field F] [CharZero F] (D : Derivation ℤ F F) (p : ℚ[X]) (x : F) :
    D (aeval x p) = aeval x p.derivative * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow]
    simp only [aeval_mul, aeval_C, aeval_X_pow, Derivation.leibniz, smul_eq_mul,
      show ∀ q : ℚ, algebraMap ℚ F q = (q : F) from fun _ => rfl,
      D_rat, mul_zero, add_zero, Rat.cast_mul, Rat.cast_natCast]
    cases n with
    | zero => simp
    | succ k =>
      rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
      ring

lemma aeval_rat_ne_zero {F : Type} [Field F] [CharZero F] (D : Derivation ℤ F F)
    {x : F} (hx : D x = 1) : ∀ p : ℚ[X], p ≠ 0 → aeval x p ≠ 0 := by
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp
    by_cases h0 : d = 0
    · subst h0
      rw [eq_C_of_natDegree_eq_zero hn] at hp ⊢
      have hc : p.coeff 0 ≠ 0 := fun e => hp (by rw [e, map_zero])
      simpa [aeval_C] using (Rat.cast_ne_zero (α := F)).mpr hc
    · intro he
      have hd : p.derivative ≠ 0 := by
        intro hder
        have hdeg := (Polynomial.derivative_eq_zero (p := p)).mp hder
        exact h0 (hn.symm.trans hdeg)
      have hlt : p.derivative.natDegree < d := by
        rw [← hn]
        exact natDegree_derivative_lt (by omega)
      have hde := congrArg D he
      rw [D_aeval_rat, hx, mul_one, map_zero] at hde
      exact ih p.derivative.natDegree hlt p.derivative rfl hd hde

lemma exists_rat_pow_factor {F R : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [CommRing R] [IsDomain R] [Algebra R F] (D : Derivation ℤ F F)
    {u : F} (hu0 : u ≠ 0) (hua : IsAlgebraic R u) (r : ℚ) :
    ∃ w : F, w ≠ 0 ∧ IsAlgebraic R w ∧ u * D w = (r : F) * D u * w := by
  have hd_pos : 0 < r.den := r.pos
  have hd_ne : (r.den : F) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hzpow_ne : u ^ r.num ≠ 0 := zpow_ne_zero r.num hu0
  have hp_deg : (X ^ r.den - C (u ^ r.num) : F[X]).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_X_pow]
      exact_mod_cast r.den_ne_zero
    · rw [degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd_pos)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ r.den - C (u ^ r.num) : F[X]) hp_deg
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hw
  have hw0 : w ≠ 0 := fun e => hzpow_ne (by rw [← hw, e, zero_pow r.den_ne_zero])
  have hwa : IsAlgebraic R w := by
    have hpow : IsAlgebraic R (w ^ r.den) := by
      rw [hw]
      cases hnum : r.num with
      | ofNat k =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hua.pow k
      | negSucc k =>
        rw [zpow_negSucc]
        exact alg_inv (pow_ne_zero (k + 1) hu0) (hua.pow (k + 1))
    exact IsAlgebraic.of_pow hd_pos hpow
  refine ⟨w, hw0, hwa, ?_⟩
  have hdw := congrArg D hw
  have lp := log_power D w r.den
  have lq := D_zpow D hu0 r.num
  rw [hdw] at lp
  have hEq : (r.den : F) * (u * D w) * w ^ r.den = (r.num : F) * D u * w * w ^ r.den := by
    rw [hw] at lp ⊢
    linear_combination -u * lp + w * lq
  have hEq2 : (r.den : F) * (u * D w) = (r.num : F) * D u * w :=
    mul_right_cancel₀ (pow_ne_zero r.den hw0) hEq
  rw [Rat.cast_def]
  apply mul_left_cancel₀ hd_ne
  have hdiv : (r.den : F) * ((r.num : F) / (r.den : F) * D u * w) = (r.num : F) * D u * w := by
    field_simp [hd_ne]
  rw [hdiv]
  exact hEq2

lemma alg_of_wronskian {F R : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra R F]
    (D : Derivation ℤ F F)
    (hc : ∀ z, D z = 0 → IsAlgebraic R z)
    {P Q S u₁ u₂ y : F} (hP : P ≠ 0)
    (hu₁ : P * D (D u₁) + Q * D u₁ + S * u₁ = 0)
    (hu₂ : P * D (D u₂) + Q * D u₂ + S * u₂ = 0)
    (hy : P * D (D y) + Q * D y + S * y = 0)
    (ha₁ : IsAlgebraic R u₁) (ha₂ : IsAlgebraic R u₂)
    (hW : u₁ * D u₂ - u₂ * D u₁ ≠ 0) :
    IsAlgebraic R y := by
  let W := u₁ * D u₂ - u₂ * D u₁
  let W₁ := y * D u₂ - u₂ * D y
  let W₂ := u₁ * D y - y * D u₁
  have hDW : P * D W = -Q * W := by
    unfold W
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination u₁ * hu₂ - u₂ * hu₁
  have hDW₁ : P * D W₁ = -Q * W₁ := by
    unfold W₁
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination y * hu₂ - u₂ * hy
  have hDW₂ : P * D W₂ = -Q * W₂ := by
    unfold W₂
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination u₁ * hy - y * hu₁
  have hc₁ : D (W₁ / W) = 0 := constant_ratio D W₁ W hW (by
    apply mul_left_cancel₀ hP
    linear_combination W * hDW₁ - W₁ * hDW)
  have hc₂ : D (W₂ / W) = 0 := constant_ratio D W₂ W hW (by
    apply mul_left_cancel₀ hP
    linear_combination W * hDW₂ - W₂ * hDW)
  have heq : y = (W₁ / W) * u₁ + (W₂ / W) * u₂ := by
    apply mul_left_cancel₀ hW
    have hmul : W * ((W₁ / W) * u₁ + (W₂ / W) * u₂) = W₁ * u₁ + W₂ * u₂ := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hW, mul_div_cancel₀ _ hW]
    rw [hmul]
    dsimp only [W, W₁, W₂]
    ring
  rw [heq]
  exact ((hc _ hc₁).mul ha₁).add ((hc _ hc₂).mul ha₂)

end Helpers

/-! ### Kummer Symmetries of `AllHypergeomAlg` -/

theorem symm_ab {a b c : ℚ} (h : AllHypergeomAlg a b c) : AllHypergeomAlg b a c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  apply h F R D hc hDalg x y hxa hx
  unfold HypergeomEq at he ⊢
  push_cast at he ⊢
  linear_combination he

theorem reflect_one_sub {a b c : ℚ} (h : AllHypergeomAlg a b (a + b + 1 - c)) :
    AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  let D₁ : Derivation ℤ F F := (-1 : F) • D
  have hD₁ (z : F) : D₁ z = -D z := by change (-1 : F) * D z = -D z; ring
  have hc₁ : ∀ z, D₁ z = 0 → IsAlgebraic R z := fun z hz =>
    hc z (by rw [hD₁] at hz; exact neg_eq_zero.mp hz)
  have hDalg₁ : ∀ z, IsAlgebraic R z → IsAlgebraic R (D₁ z) := fun z hz => by
    rw [hD₁]; exact (hDalg z hz).neg
  have hx₁ : D₁ (1 - x) = 1 := by rw [hD₁, map_sub, Derivation.map_one_eq_zero, hx]; ring
  apply h F R D₁ hc₁ hDalg₁ (1 - x) y (isAlgebraic_one.sub hxa) hx₁
  unfold HypergeomEq at he ⊢
  simp only [hD₁, map_neg, neg_neg]
  push_cast at he ⊢
  linear_combination he

theorem gauge_zero {a b c : ℚ} (h : AllHypergeomAlg (a + 1 - c) (b + 1 - c) (2 - c)) :
    AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  have hx0 : x ≠ 0 := x_ne_zero D hx
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D hx0 hxa (c - 1)
  rw [hx, mul_one] at hdw
  let u := w * y
  have hdu : x * D u = x * w * D y + ((c - 1 : ℚ) : F) * w * y := by
    unfold u
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination y * hdw
  have hddu : x ^ 2 * D (D u) =
      x ^ 2 * w * D (D y) + 2 * ((c - 1 : ℚ) : F) * x * w * D y +
        ((c - 1 : ℚ) : F) * ((c - 2 : ℚ) : F) * w * y := by
    have h' := congrArg D hdu
    simp only [Derivation.leibniz, smul_eq_mul, hx, map_add, D_rat, mul_zero, add_zero] at h'
    push_cast at hdw hdu h' ⊢
    linear_combination x * h' - hdu + (x * D y + ((c : F) - 1) * y) * hdw
  have hu_eq : HypergeomEq D (a + 1 - c) (b + 1 - c) (2 - c) x u := by
    unfold HypergeomEq at he ⊢
    apply mul_left_cancel₀ hx0
    push_cast at he hdu hddu ⊢
    unfold u
    linear_combination (1 - x) * hddu +
      ((2 - (c : F) - ((a : F) + (b : F) + 3 - 2 * (c : F)) * x) * hdu) +
      (x * w) * he
  have hua : IsAlgebraic R u := h F R D hc hDalg x u hxa hx hu_eq
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hw0) hwa hua

theorem gauge_one {a b c : ℚ} (h : AllHypergeomAlg (c - a) (c - b) c) :
    AllHypergeomAlg a b c := by
  apply reflect_one_sub
  apply gauge_zero
  apply reflect_one_sub
  apply symm_ab
  convert h using 1 <;> ring

theorem invert_x {a b c : ℚ} (h : AllHypergeomAlg a (a + 1 - c) (a + 1 - b)) :
    AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  have hx0 : x ≠ 0 := x_ne_zero D hx
  let t : F := x⁻¹
  have hta : IsAlgebraic R t := alg_inv hx0 hxa
  let D₁ : Derivation ℤ F F := (-(x ^ 2)) • D
  have hD₁ (z : F) : D₁ z = -(x ^ 2) * D z := rfl
  have hc₁ : ∀ z, D₁ z = 0 → IsAlgebraic R z := fun z hz =>
    hc z ((mul_eq_zero.mp (hD₁ z ▸ hz)).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hx0)))
  have hDalg₁ : ∀ z, IsAlgebraic R z → IsAlgebraic R (D₁ z) := fun z hz => by
    rw [hD₁]; exact (hxa.pow 2).neg.mul (hDalg z hz)
  have hdt : D₁ t = 1 := by
    rw [hD₁, D_inv D hx0, hx]
    field_simp [hx0]
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D hx0 hxa a
  rw [hx, mul_one] at hdw
  let u := w * y
  have hdu : D₁ u = -x ^ 2 * w * D y - (a : F) * x * w * y := by
    rw [hD₁]; unfold u
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination -x * y * hdw
  have hddu : D₁ (D₁ u) =
      x ^ 4 * w * D (D y) + 2 * ((a : F) + 1) * x ^ 3 * w * D y +
        (a : F) * ((a : F) + 1) * x ^ 2 * w * y := by
    have h' := congrArg D hdu
    simp only [map_sub, map_neg, Derivation.leibniz, smul_eq_mul, D_rat, mul_zero, add_zero,
      Derivation.leibniz_pow, hx, mul_one, nsmul_eq_mul] at h'
    rw [hD₁, h']
    push_cast at hdw ⊢
    linear_combination (x ^ 3 * D y + (a : F) * x ^ 2 * y) * hdw
  have hu_eq : HypergeomEq D₁ a (a + 1 - c) (a + 1 - b) t u := by
    unfold HypergeomEq at he ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
    rw [mul_zero]
    have hxt : x * t = 1 := mul_inv_cancel₀ hx0
    have h1 : x ^ 2 * (t * (1 - t)) = x - 1 := by
      unfold t; field_simp [hx0]
    have h2 : x ^ 2 * (((a + 1 - b : ℚ) : F) - ((a + (a + 1 - c) + 1 : ℚ) : F) * t) =
        x ^ 2 * ((a + 1 - b : ℚ) : F) - x * ((a + (a + 1 - c) + 1 : ℚ) : F) := by
      unfold t; field_simp [hx0]
    have hrew : x ^ 2 * (t * (1 - t) * D₁ (D₁ u) +
        (((a + 1 - b : ℚ) : F) - ((a + (a + 1 - c) + 1 : ℚ) : F) * t) * D₁ u -
        ((a * (a + 1 - c) : ℚ) : F) * u) =
        (x - 1) * D₁ (D₁ u) +
        (x ^ 2 * ((a + 1 - b : ℚ) : F) - x * ((a + (a + 1 - c) + 1 : ℚ) : F)) * D₁ u -
        x ^ 2 * ((a * (a + 1 - c) : ℚ) : F) * u := by
      rw [mul_sub, mul_add, ← mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
    rw [hrew]
    push_cast at he hdu hddu ⊢
    unfold u
    linear_combination (x - 1) * hddu +
      (x ^ 2 * ((a : F) + 1 - (b : F)) - x * (2 * (a : F) + 2 - (c : F))) * hdu -
      (x ^ 3 * w) * he
  have hua : IsAlgebraic R u := h F R D₁ hc₁ hDalg₁ t u hta hdt hu_eq
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hw0) hwa hua

/-! ### Gauss Contiguous Shifts of `AllHypergeomAlg` -/

theorem shift_a_add_one {a b c : ℚ} (ha : a ≠ 0) (hca : c - a - 1 ≠ 0)
    (h : AllHypergeomAlg (a + 1) b c) : AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  let y₁ : F := (a : F) * y + x * D y
  have hdy₁ : D y₁ = ((a : F) + 1) * D y + x * D (D y) := by
    unfold y₁
    simp only [map_add, Derivation.leibniz, smul_eq_mul, D_rat, mul_zero, add_zero, hx, one_mul]
    ring
  have hdy₁_rel : (1 - x) * D y₁ = (((a : F) + 1 - (c : F) + (b : F) * x) * D y +
      (a : F) * (b : F) * y) := by
    unfold HypergeomEq at he
    push_cast at he
    linear_combination (1 - x) * hdy₁ + he
  have hinv : ((a * (c - a - 1) : ℚ) : F) * y =
      x * (1 - x) * D y₁ - (((a + 1 - c : ℚ) : F) + (b : F) * x) * y₁ := by
    have he1 : y₁ = (a : F) * y + x * D y := rfl
    push_cast
    linear_combination -x * hdy₁_rel - ((a : F) + 1 - (c : F) + (b : F) * x) * he1
  have hddu₁ : (1 - x) * D (D y₁) =
      (((a : F) + 1 - (c : F) + (b : F) * x) * D (D y) + ((a : F) + 1) * (b : F) * D y + D y₁) := by
    have h' := congrArg D hdy₁_rel
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      D_rat, mul_zero, add_zero, hx, mul_one] at h'
    linear_combination h'
  have hy₁_eq : HypergeomEq D (a + 1) b c x y₁ := by
    unfold HypergeomEq at he ⊢
    apply mul_left_cancel₀ hx1
    rw [mul_zero]
    have he1 : y₁ = (a : F) * y + x * D y := rfl
    push_cast at he ⊢
    linear_combination x * (1 - x) * hddu₁ +
      ((c : F) - ((a : F) + (b : F) + 1) * x) * hdy₁_rel +
      ((a : F) + 1 - (c : F) + (b : F) * x) * he -
      ((1 - x) * ((a : F) + 1) * (b : F)) * he1
  have hy₁_alg : IsAlgebraic R y₁ := h F R D hc hDalg x y₁ hxa hx hy₁_eq
  have hdy₁_alg : IsAlgebraic R (D y₁) := hDalg y₁ hy₁_alg
  have hrhs_alg : IsAlgebraic R (x * (1 - x) * D y₁ - (((a + 1 - c : ℚ) : F) + (b : F) * x) * y₁) :=
    ((hxa.mul (isAlgebraic_one.sub hxa)).mul hdy₁_alg).sub
      (((alg_rat (a + 1 - c)).add ((alg_rat b).mul hxa)).mul hy₁_alg)
  rw [← hinv] at hrhs_alg
  have hcoeff_ne : ((a * (c - a - 1) : ℚ) : F) ≠ 0 :=
    (Rat.cast_ne_zero (α := F)).mpr (mul_ne_zero ha hca)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hcoeff_ne) (alg_rat _) hrhs_alg

theorem shift_a_sub_one {a b c : ℚ} (ha1 : a - 1 ≠ 0) (hca : c - a ≠ 0)
    (h : AllHypergeomAlg (a - 1) b c) : AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  let y₁ : F := x * (1 - x) * D y - (((a - c : ℚ) : F) + (b : F) * x) * y
  have hdy₁ : D y₁ = ((a : F) - 1) * ((b : F) * y - (1 - x) * D y) := by
    unfold y₁
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      D_rat, mul_zero, add_zero, hx, mul_one]
    unfold HypergeomEq at he
    push_cast at he ⊢
    linear_combination he
  have hinv : (((a - 1) * (c - a) : ℚ) : F) * y = ((a - 1 : ℚ) : F) * y₁ + x * D y₁ := by
    have he1 : y₁ = x * (1 - x) * D y - (((a - c : ℚ) : F) + (b : F) * x) * y := rfl
    push_cast at he1 ⊢
    linear_combination -x * hdy₁ - ((a : F) - 1) * he1
  have hddy₁ : x * (1 - x) * D (D y₁) =
      ((a : F) - 1) * ((1 - x) * ((c : F) - (a : F) * x) * D y - (1 - x) * (a : F) * (b : F) * y) := by
    have h' := congrArg D hdy₁
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      D_rat, mul_zero, add_zero, hx] at h'
    unfold HypergeomEq at he
    push_cast at he
    linear_combination x * (1 - x) * h' - ((a : F) - 1) * (1 - x) * he
  have hy₁_eq : HypergeomEq D (a - 1) b c x y₁ := by
    unfold HypergeomEq
    have he1 : y₁ = x * (1 - x) * D y - (((a - c : ℚ) : F) + (b : F) * x) * y := rfl
    push_cast at he1 ⊢
    linear_combination hddy₁ + ((c : F) - ((a : F) + (b : F)) * x) * hdy₁ -
      ((a : F) - 1) * (b : F) * he1
  have hy₁_alg : IsAlgebraic R y₁ := h F R D hc hDalg x y₁ hxa hx hy₁_eq
  have hrhs_alg : IsAlgebraic R (((a - 1 : ℚ) : F) * y₁ + x * D y₁) :=
    ((alg_rat (a - 1)).mul hy₁_alg).add (hxa.mul (hDalg y₁ hy₁_alg))
  rw [← hinv] at hrhs_alg
  have hcoeff_ne : (((a - 1) * (c - a) : ℚ) : F) ≠ 0 :=
    (Rat.cast_ne_zero (α := F)).mpr (mul_ne_zero ha1 hca)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hcoeff_ne) (alg_rat _) hrhs_alg

theorem shift_abc_add_one {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : AllHypergeomAlg (a + 1) (b + 1) (c + 1)) : AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  have hdy_eq : HypergeomEq D (a + 1) (b + 1) (c + 1) x (D y) := by
    have h' := congrArg D he
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      D_rat, mul_zero, add_zero, hx, map_zero] at h'
    unfold HypergeomEq
    push_cast at h' ⊢
    linear_combination h'
  have hdy_alg : IsAlgebraic R (D y) := h F R D hc hDalg x (D y) hxa hx hdy_eq
  have hddy_alg : IsAlgebraic R (D (D y)) := hDalg (D y) hdy_alg
  have hinv : ((a * b : ℚ) : F) * y =
      x * (1 - x) * D (D y) + ((c : F) - ((a + b + 1 : ℚ) : F) * x) * D y := by
    unfold HypergeomEq at he
    linear_combination -he
  have hrhs_alg : IsAlgebraic R (x * (1 - x) * D (D y) +
      ((c : F) - ((a + b + 1 : ℚ) : F) * x) * D y) :=
    ((hxa.mul (isAlgebraic_one.sub hxa)).mul hddy_alg).add
      (((alg_rat c).sub ((alg_rat (a + b + 1)).mul hxa)).mul hdy_alg)
  rw [← hinv] at hrhs_alg
  have hcoeff_ne : ((a * b : ℚ) : F) ≠ 0 :=
    (Rat.cast_ne_zero (α := F)).mpr (mul_ne_zero ha hb)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hcoeff_ne) (alg_rat _) hrhs_alg

theorem shift_abc_sub_one {a b c : ℚ} (ha1 : a - 1 ≠ 0) (hb1 : b - 1 ≠ 0)
    (h : AllHypergeomAlg (a - 1) (b - 1) (c - 1)) : AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  let y₁ : F := x * (1 - x) * D y + (((c - 1 : ℚ) : F) - ((a + b - 1 : ℚ) : F) * x) * y
  have hdy₁ : D y₁ = (((a - 1) * (b - 1) : ℚ) : F) * y := by
    unfold y₁
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      D_rat, mul_zero, add_zero, hx, mul_one]
    unfold HypergeomEq at he
    push_cast at he ⊢
    linear_combination he
  have hddy₁ : D (D y₁) = (((a - 1) * (b - 1) : ℚ) : F) * D y := by
    rw [hdy₁, Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_rat, mul_zero, add_zero]
  have hy₁_eq : HypergeomEq D (a - 1) (b - 1) (c - 1) x y₁ := by
    unfold HypergeomEq
    rw [hddy₁, hdy₁]
    unfold y₁
    push_cast
    ring
  have hy₁_alg : IsAlgebraic R y₁ := h F R D hc hDalg x y₁ hxa hx hy₁_eq
  have hdy₁_alg : IsAlgebraic R (D y₁) := hDalg y₁ hy₁_alg
  rw [hdy₁] at hdy₁_alg
  have hcoeff_ne : (((a - 1) * (b - 1) : ℚ) : F) ≠ 0 :=
    (Rat.cast_ne_zero (α := F)).mpr (mul_ne_zero ha1 hb1)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hcoeff_ne) (alg_rat _) hdy₁_alg

private lemma not_int_add_int {q : ℚ} (hq : ∀ n : ℤ, q ≠ n) (m : ℤ) :
    ∀ n : ℤ, q + m ≠ n := fun n e => hq (n - m) (by push_cast; linarith)

private lemma not_int_sub_int {q : ℚ} (hq : ∀ n : ℤ, q ≠ n) (m : ℤ) :
    ∀ n : ℤ, q - m ≠ n := fun n e => hq (n + m) (by push_cast; linarith)

private lemma ne_zero_of_not_int {q : ℚ} (hq : ∀ n : ℤ, q ≠ n) : q ≠ 0 :=
  by simpa using hq 0

theorem shift_a_int {a b c : ℚ} (ha : ∀ n : ℤ, a ≠ n) (hca : ∀ n : ℤ, c - a ≠ n)
    (m : ℤ) : AllHypergeomAlg (a + m) b c → AllHypergeomAlg a b c := by
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    intro h
    have hk : AllHypergeomAlg (a + 1) b c := by
      apply ih (not_int_add_int ha 1) (by
        intro n e; exact hca (n + 1) (by push_cast at e ⊢; linarith))
      convert h using 1; push_cast; ring
    exact shift_a_add_one (ne_zero_of_not_int ha) (by
      intro e; exact hca 1 (by push_cast; linarith)) hk
  | pred k ih =>
    intro h
    have hk : AllHypergeomAlg (a - 1) b c := by
      apply ih (not_int_sub_int ha 1) (by
        intro n e; exact hca (n - 1) (by push_cast at e ⊢; linarith))
      convert h using 1; push_cast; ring
    exact shift_a_sub_one (by intro e; exact ha 1 (by push_cast; linarith))
      (ne_zero_of_not_int hca) hk

theorem shift_abc_int {a b c : ℚ} (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (k : ℤ) : AllHypergeomAlg (a + k) (b + k) (c + k) → AllHypergeomAlg a b c := by
  induction k generalizing a b c with
  | zero => simp
  | succ k ih =>
    intro h
    have hk : AllHypergeomAlg (a + 1) (b + 1) (c + 1) := by
      apply ih (not_int_add_int ha 1) (not_int_add_int hb 1)
      convert h using 1 <;> (push_cast; ring)
    exact shift_abc_add_one (ne_zero_of_not_int ha) (ne_zero_of_not_int hb) hk
  | pred k ih =>
    intro h
    have hk : AllHypergeomAlg (a - 1) (b - 1) (c - 1) := by
      apply ih (not_int_sub_int ha 1) (not_int_sub_int hb 1)
      convert h using 1 <;> (push_cast; ring)
    exact shift_abc_sub_one (by intro e; exact ha 1 (by push_cast; linarith))
      (by intro e; exact hb 1 (by push_cast; linarith)) hk

theorem shift_int {a b c : ℚ}
    (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (hca : ∀ n : ℤ, c - a ≠ n) (hcb : ∀ n : ℤ, c - b ≠ n)
    (m n k : ℤ) (h : AllHypergeomAlg (a + m) (b + n) (c + k)) :
    AllHypergeomAlg a b c := by
  apply shift_abc_int ha hb k
  apply shift_a_int (not_int_add_int ha k) (by
    intro z e; exact hca z (by linarith)) (m - k)
  apply symm_ab
  apply shift_a_int (not_int_add_int hb k) (by
    intro z e; exact hcb z (by linarith)) (n - k)
  apply symm_ab
  convert h using 1 <;> (push_cast; ring)

/-! ### Dihedral Family -/

theorem allHypergeomAlg_dihedral (r : ℚ) (hr : r ≠ 0) : AllHypergeomAlg r (-r) (1 / 2) := by
  intro F R _ _ _ _ _ _ _ D hc _ x y hxa hx he
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  let t : F := 2 * x - 1
  have hdt : D t = 2 := by
    unfold t
    have h2 : D (2 : F) = 0 := D_ofNat D 2
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      h2, mul_zero, add_zero, hx, mul_one, sub_zero]
  have hta : IsAlgebraic R t := ((alg_nat 2).mul hxa).sub isAlgebraic_one
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    have e : t ^ 2 - 1 = -4 * x * (1 - x) := by unfold t; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx0) hx1
  have hdeg : (X ^ 2 - C (t ^ 2 - 1) : F[X]).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_X_pow]; exact_mod_cast (by decide : 2 ≠ 0)
    · rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 - C (t ^ 2 - 1) : F[X]) hdeg
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hw
  have hw0 : w ≠ 0 := fun e => ht2 (by rw [← hw, e]; ring)
  have hwa : IsAlgebraic R w :=
    IsAlgebraic.of_pow (by decide : 0 < 2) (hw.symm ▸ (hta.pow 2).sub isAlgebraic_one)
  have hdw : w * D w = 2 * t := by
    have h' := congrArg D (show w * w = t * t - 1 by linear_combination hw)
    simp only [map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, hdt] at h'
    apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    linear_combination h'
  let z : F := t + w
  have hz_mul : z * (t - w) = 1 := by unfold z; linear_combination -hw
  have hz0 : z ≠ 0 := left_ne_zero_of_mul (hz_mul.trans_ne one_ne_zero)
  have hza : IsAlgebraic R z := hta.add hwa
  have hdz : w * D z = 2 * z := by
    unfold z
    rw [map_add, hdt]
    linear_combination hdw
  obtain ⟨u₁, hu₁0, ha₁, hdu₁_raw⟩ := exists_rat_pow_factor (R := R) D hz0 hza r
  have hdu₁ : w * D u₁ = 2 * (r : F) * u₁ := by
    apply mul_left_cancel₀ hz0
    linear_combination w * hdu₁_raw + (r : F) * u₁ * hdz
  let u₂ : F := u₁⁻¹
  have ha₂ : IsAlgebraic R u₂ := alg_inv hu₁0 ha₁
  have hdu₂ : w * D u₂ = -(2 * (r : F)) * u₂ := by
    unfold u₂
    rw [D_inv D hu₁0]
    have h1 : u₁ * u₁⁻¹ = 1 := mul_inv_cancel₀ hu₁0
    apply mul_left_cancel₀ (pow_ne_zero 2 hu₁0)
    have lhs : u₁ ^ 2 * (w * (-(D u₁) / u₁ ^ 2)) = -(w * D u₁) := by field_simp [hu₁0]
    have rhs : u₁ ^ 2 * (-(2 * (r : F)) * u₁⁻¹) = -(2 * (r : F) * u₁) := by
      linear_combination -(2 * (r : F) * u₁) * h1
    rw [lhs, rhs]
    linear_combination -hdu₁
  have hsol (u : F) (s : F) (hs : s ^ 2 = (r : F) ^ 2) (hdu : w * D u = 2 * s * u) :
      x * (1 - x) * D (D u) + (((1 / 2 : ℚ) : F) - ((r + (-r) + 1 : ℚ) : F) * x) * D u +
        (-((r * (-r) : ℚ) : F)) * u = 0 := by
    have h' := congrArg D hdu
    simp only [Derivation.leibniz, smul_eq_mul] at h'
    have hds : D s = 0 := by
      have hsq := congrArg D hs
      rw [show (r : F) ^ 2 = ((r ^ 2 : ℚ) : F) from by simp [sq], D_rat] at hsq
      have ls := log_power D s 2
      have hs0 : s ≠ 0 := fun e => (Rat.cast_ne_zero (α := F)).mpr hr (by
        have h0 : (r : F) ^ 2 = 0 := by rw [← hs, e]; ring
        exact sq_eq_zero_iff.mp h0)
      rw [hsq, mul_zero] at ls
      have h2s : (2 : F) * s ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0)
      exact (mul_eq_zero.mp (show (2 : F) * s ^ 2 * D s = 0 by linear_combination -ls)).resolve_left h2s
    have h'2 : w * D (D u) + D w * D u = 2 * s * D u := by
      have h2 : D (2 : F) = 0 := D_ofNat D 2
      rw [hds, h2] at h'
      linear_combination h'
    have hw2 : w ^ 2 = -4 * x * (1 - x) := by unfold t at hw; linear_combination hw
    have h2t : 2 * t = -4 * ((1 / 2 : F) - x) := by unfold t; ring
    push_cast
    apply mul_left_cancel₀ (by norm_num : (-4 : F) ≠ 0)
    linear_combination w * h'2 - D u * hdw + 2 * s * hdu - D (D u) * hw2 - D u * h2t + 4 * u * hs
  have hW : u₁ * D u₂ - u₂ * D u₁ ≠ 0 := by
    intro e
    have he2 : -4 * (r : F) = 0 := by
      have hu12 : u₁ * u₂ = 1 := mul_inv_cancel₀ hu₁0
      linear_combination w * e - u₁ * hdu₂ + u₂ * hdu₁ + 4 * (r : F) * hu12
    exact (mul_ne_zero (by norm_num : (-4 : F) ≠ 0) ((Rat.cast_ne_zero (α := F)).mpr hr)) he2
  have hP : x * (1 - x) ≠ 0 := mul_ne_zero hx0 hx1
  refine alg_of_wronskian D hc hP
    (hsol u₁ (r : F) rfl hdu₁)
    (hsol u₂ (-(r : F)) (by ring) (by linear_combination hdu₂))
    ?_ ha₁ ha₂ hW
  unfold HypergeomEq at he
  linear_combination he

/-! ### General Rational Pullback with Algebraic Gauge Factor -/

theorem pullback_hypergeom {a0 b0 c0 a1 b1 c1 : ℚ}
    (h0 : AllHypergeomAlg a0 b0 c0)
    (hstep : ∀ (F R : Type) [Field F] [CharZero F] [IsAlgClosed F]
      [CommRing R] [IsDomain R] [Algebra R F] [FaithfulSMul R F]
      (D : Derivation ℤ F F) (x : F), IsAlgebraic R x → D x = 1 →
      ∃ z dz ddz g dg w : F,
        IsAlgebraic R z ∧ IsAlgebraic R dz ∧ dz ≠ 0 ∧ z ≠ 0 ∧ 1 - z ≠ 0 ∧
        D z = dz ∧ D dz = ddz ∧ D g = dg ∧
        w ≠ 0 ∧ IsAlgebraic R w ∧ D w = g * w ∧
        -ddz / dz - 2 * g + dz * ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) / (z * (1 - z)) =
          ((c1 : F) - ((a1 + b1 + 1 : ℚ) : F) * x) / (x * (1 - x)) ∧
        -dg + g ^ 2 + g * ddz / dz -
          g * dz * ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) / (z * (1 - z)) -
          ((a0 * b0 : ℚ) : F) * dz ^ 2 / (z * (1 - z)) =
          -((a1 * b1 : ℚ) : F) / (x * (1 - x))) :
    AllHypergeomAlg a1 b1 c1 := by
  intro F R _ _ _ _ _ _ _ D hc hDalg x y hxa hx he
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  obtain ⟨z, dz, ddz, g, dg, w, hza, hdza, hdz0, hz0, hz1, hDz, hDdz, hDg,
    hw0, hwa, hDw, hP, hQ⟩ := hstep F R D x hxa hx
  let D₁ : Derivation ℤ F F := dz⁻¹ • D
  have hD₁ (v : F) : D₁ v = dz⁻¹ * D v := rfl
  have hc₁ : ∀ v, D₁ v = 0 → IsAlgebraic R v := fun v hv =>
    hc v ((mul_eq_zero.mp (hD₁ v ▸ hv)).resolve_left (inv_ne_zero hdz0))
  have hDalg₁ : ∀ v, IsAlgebraic R v → IsAlgebraic R (D₁ v) := fun v hv => by
    rw [hD₁]; exact (alg_inv hdz0 hdza).mul (hDalg v hv)
  have hD₁z : D₁ z = 1 := by rw [hD₁, hDz, inv_mul_cancel₀ hdz0]
  let u : F := y / w
  have hyu : y = w * u := (mul_div_cancel₀ y hw0).symm
  have hdu : D₁ u = (D y - g * y) / (dz * w) := by
    rw [hD₁]; unfold u
    rw [D_div D hw0, hDw]
    field_simp [hw0, hdz0]
  have hdu_mul : dz * w * D₁ u = D y - g * y := by
    rw [hdu]; field_simp [hdz0, hw0]
  have hddu : dz ^ 2 * w * D₁ (D₁ u) =
      D (D y) + (-ddz / dz - 2 * g) * D y + (-dg + g ^ 2 + g * ddz / dz) * y := by
    have h' := congrArg D hdu_mul
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hDdz, hDw, hDg] at h'
    have hD_D₁ : D (D₁ u) = dz * D₁ (D₁ u) := by
      change D (D₁ u) = dz * (dz⁻¹ * D (D₁ u))
      rw [← mul_assoc, mul_inv_cancel₀ hdz0, one_mul]
    rw [hD_D₁] at h'
    apply mul_left_cancel₀ hdz0
    field_simp [hdz0]
    linear_combination dz * h' - (ddz + dz * g) * hdu_mul
  have hu_eq : HypergeomEq D₁ a0 b0 c0 z u := by
    unfold HypergeomEq at he ⊢
    have hfac : dz ^ 2 * w / (z * (1 - z)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero 2 hdz0) hw0) (mul_ne_zero hz0 hz1)
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    have hcomb : dz ^ 2 * w / (z * (1 - z)) *
        (z * (1 - z) * D₁ (D₁ u) + ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) * D₁ u -
          ((a0 * b0 : ℚ) : F) * u) =
        D (D y) +
          (-ddz / dz - 2 * g + dz * ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) / (z * (1 - z))) * D y +
          (-dg + g ^ 2 + g * ddz / dz -
            g * dz * ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) / (z * (1 - z)) -
            ((a0 * b0 : ℚ) : F) * dz ^ 2 / (z * (1 - z))) * y := by
      have h1 : dz ^ 2 * w / (z * (1 - z)) * (z * (1 - z) * D₁ (D₁ u)) = dz ^ 2 * w * D₁ (D₁ u) := by
        field_simp [hz0, hz1]
      have h2 : dz ^ 2 * w / (z * (1 - z)) * (((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) * D₁ u) =
          dz * ((c0 : F) - ((a0 + b0 + 1 : ℚ) : F) * z) / (z * (1 - z)) * (dz * w * D₁ u) := by
        field_simp [hz0, hz1]
      have h3 : dz ^ 2 * w / (z * (1 - z)) * (((a0 * b0 : ℚ) : F) * u) =
          ((a0 * b0 : ℚ) : F) * dz ^ 2 / (z * (1 - z)) * y := by
        unfold u; field_simp [hz0, hz1, hw0]
      rw [mul_sub, mul_add, h1, h2, h3, hddu, hdu_mul]
      ring
    rw [hcomb, hP, hQ]
    have hx01 : x * (1 - x) ≠ 0 := mul_ne_zero hx0 hx1
    apply mul_left_cancel₀ hx01
    field_simp [hx0, hx1]
    linear_combination he
  have hua : IsAlgebraic R u := h0 F R D₁ hc₁ hDalg₁ z u hza hD₁z hu_eq
  rw [hyu]
  exact hwa.mul hua

/-- Degree-2 quadratic pullback `z = 4 * x * (1 - x)` with trivial gauge factor `w = 1`. -/
theorem pullback_R2 {a0 b0 : ℚ} (h0 : AllHypergeomAlg a0 b0 (a0 + b0 + 1 / 2)) :
    AllHypergeomAlg (2 * a0) (2 * b0) (a0 + b0 + 1 / 2) := by
  apply pullback_hypergeom h0
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  have h12x : 1 - 2 * x ≠ 0 := by
    have hp : (1 - C 2 * X : ℚ[X]) ≠ 0 := by
      intro e
      have h := congrArg (fun p : ℚ[X] => p.coeff 0) e
      simp at h
    have hne := aeval_rat_ne_zero D hx (1 - C 2 * X) hp
    simpa [map_sub, map_mul, aeval_C, aeval_X, map_one, map_ofNat] using hne
  have h4 : (4 - 8 * x : F) ≠ 0 := fun e => h12x (by linear_combination e / 4)
  have hz0 : 4 * x * (1 - x) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx0) hx1
  have hz1 : 1 - 4 * x * (1 - x) ≠ 0 := by
    have e : 1 - 4 * x * (1 - x) = (1 - 2 * x) ^ 2 := by ring
    rw [e]; exact pow_ne_zero 2 h12x
  refine ⟨4 * x * (1 - x), 4 - 8 * x, -8, 0, 0, 1, ?_, ?_, h4, hz0, hz1, ?_, ?_, ?_,
    one_ne_zero, isAlgebraic_one, ?_, ?_, ?_⟩
  · exact ((alg_nat 4).mul hxa).mul (isAlgebraic_one.sub hxa)
  · exact (alg_nat 4).sub ((alg_nat 8).mul hxa)
  · have hD4 : D (4 : F) = 0 := D_ofNat D 4
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
      hD4, mul_zero, add_zero, hx, mul_one]; ring
  · have hD4 : D (4 : F) = 0 := D_ofNat D 4
    have hD8 : D (8 : F) = 0 := D_ofNat D 8
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hD4, hD8, mul_zero, add_zero, hx, mul_one]; ring
  · exact map_zero D
  · rw [Derivation.map_one_eq_zero, zero_mul]
  · push_cast
    field_simp [hx0, hx1, h4, hz0, hz1]
    ring
  · push_cast
    field_simp [hx0, hx1, h4, hz0, hz1]
    ring

/-! ### Adapter from `D02Klein.Cover` to `AllHypergeomAlg` -/

theorem Cover.allHypergeomAlg (A : D02Klein.Cover) :
    AllHypergeomAlg (-(1 / ((A.d * A.n : ℕ) : ℚ))) (((A.d : ℚ) - 1) / ((A.d * A.n : ℕ) : ℚ)) (1 / 2) := by
  intro F R _ _ _ _ _ _ _ D hc _ x y hxa hx he
  let R' := Subalgebra.algebraicClosure R F
  have hfaithful : FaithfulSMul R' F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have hc' : ∀ z, D z = 0 → IsAlgebraic R' z := fun z hz =>
    isAlgebraic_algebraMap (⟨z, hc z hz⟩ : R')
  have hyR' : IsAlgebraic R' y := by
    refine A.algebraic (R := R') D hc' ⟨x, hxa⟩ x y rfl hx ?_
    unfold HypergeomEq at he
    have hfac : 2 * ((A.d : F) * A.n) ^ 2 *
        (x * (1 - x) * D (D y) +
          (((1 / 2 : ℚ) : F) -
            ((-(1 / ((A.d * A.n : ℕ) : ℚ)) + (((A.d : ℚ) - 1) / ((A.d * A.n : ℕ) : ℚ)) + 1 : ℚ) : F) * x) * D y -
          ((-(1 / ((A.d * A.n : ℕ) : ℚ)) * (((A.d : ℚ) - 1) / ((A.d * A.n : ℕ) : ℚ)) : ℚ) : F) * y) =
        2 * ((A.d : F) * A.n) ^ 2 * x * (1 - x) * D (D y) +
          (A.d : F) * A.n * ((A.d : F) * A.n - 2 * ((A.d : F) - 2 + (A.d : F) * A.n) * x) * D y +
          2 * ((A.d : F) - 1) * y := by
      have hd0 : (A.d : F) ≠ 0 := Nat.cast_ne_zero.mpr A.hd.ne'
      have hn0 : (A.n : F) ≠ 0 := Nat.cast_ne_zero.mpr A.hn.ne'
      push_cast
      field_simp [hd0, hn0]
      ring
    rw [← hfac, he, mul_zero]
  exact hyR'.restrictScalars R

end D02Gauss
#print axioms D02Gauss.symm_ab
#print axioms D02Gauss.reflect_one_sub
#print axioms D02Gauss.gauge_zero
#print axioms D02Gauss.gauge_one
#print axioms D02Gauss.invert_x
#print axioms D02Gauss.shift_int
#print axioms D02Gauss.allHypergeomAlg_dihedral
#print axioms D02Gauss.pullback_hypergeom
#print axioms D02Gauss.pullback_R2
#print axioms D02Gauss.Cover.allHypergeomAlg
