/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.SchwarzPullbacks
import PCurvatureLinearODE.InterlacingClassify

/-!
Unconditional algebraicity of ALL solutions of the Gauss hypergeometric
differential equation under the Beukers–Heckman / Schwarz interlacing
condition `HypergeomInterlaces D A B C`.
-/
noncomputable section
namespace D02Gauss
open Polynomial D02Interlace

/-! ### Step 1: Non-Integrality Consequences of Interlacing and Dihedral Closure -/

private lemma rat_ne_int_of_not_dvd {D : ℕ} (hD : 0 < D) {X : ℤ} (hnd : ¬ ((D : ℤ) ∣ X)) :
    ∀ n : ℤ, ((X : ℚ) / (D : ℚ)) ≠ n := by
  intro n he
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hmul : (X : ℚ) = (D : ℚ) * (n : ℚ) := by
    rw [div_eq_iff hDne] at he; linear_combination he
  have hint : X = (D : ℤ) * n := by exact_mod_cast hmul
  exact hnd ⟨n, hint⟩

private lemma int_mul_eq_zero_of_abs_lt {D t z : ℤ} (hD : 0 < D) (h1 : -D < t) (h2 : t < D)
    (heq : t = D * z) : z = 0 := by
  by_contra hz
  rcases lt_or_gt_of_ne hz with h | h
  · have : z ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ z := by omega
    nlinarith

private lemma interlacing_non_integrality {D : ℕ} {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces D A B C) :
    ¬ ((D : ℤ) ∣ A) ∧ ¬ ((D : ℤ) ∣ B) ∧ ¬ ((D : ℤ) ∣ C) ∧
    ¬ ((D : ℤ) ∣ (C - A)) ∧ ¬ ((D : ℤ) ∣ (C - B)) ∧
    ¬ ((D : ℤ) ∣ (B - A)) ∧ ¬ ((D : ℤ) ∣ (A + B - C)) := by
  rcases hI with ⟨hD2, hA, hB, hC, hint⟩
  have h1 := hint 1 (Nat.coprime_one_left D)
  simp only [Nat.cast_one, one_mul] at h1
  have hApos : 0 < A % (D : ℤ) ∧ A % (D : ℤ) < D :=
    ⟨lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (fun e => hA (Int.dvd_of_emod_eq_zero e.symm)),
     Int.emod_lt_of_pos _ (by omega)⟩
  have hBpos : 0 < B % (D : ℤ) ∧ B % (D : ℤ) < D :=
    ⟨lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (fun e => hB (Int.dvd_of_emod_eq_zero e.symm)),
     Int.emod_lt_of_pos _ (by omega)⟩
  have hCpos : 0 < C % (D : ℤ) ∧ C % (D : ℤ) < D :=
    ⟨lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (fun e => hC (Int.dvd_of_emod_eq_zero e.symm)),
     Int.emod_lt_of_pos _ (by omega)⟩
  have hne_CA : C % (D : ℤ) ≠ A % (D : ℤ) := by intro e; rw [e] at h1; omega
  have hne_CB : C % (D : ℤ) ≠ B % (D : ℤ) := by intro e; rw [e] at h1; omega
  have hne_BA : B % (D : ℤ) ≠ A % (D : ℤ) := by intro e; rw [e] at h1; omega
  have hsub_nd : ∀ X Y : ℤ, X % (D : ℤ) ≠ Y % (D : ℤ) → ¬ ((D : ℤ) ∣ (X - Y)) := by
    intro X Y hne hdvd
    apply hne
    have hX := Int.emod_add_mul_ediv X (D : ℤ)
    have hY := Int.emod_add_mul_ediv Y (D : ℤ)
    have hX0 := Int.emod_nonneg X (by omega : (D : ℤ) ≠ 0)
    have hX1 := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < D)
    have hY0 := Int.emod_nonneg Y (by omega : (D : ℤ) ≠ 0)
    have hY1 := Int.emod_lt_of_pos Y (by omega : (0 : ℤ) < D)
    obtain ⟨q, hq⟩ := hdvd
    have hdiff : X % (D : ℤ) - Y % (D : ℤ) = (D : ℤ) * (q - X / D + Y / D) := by linarith
    have hq0 := int_mul_eq_zero_of_abs_lt (by omega) (by omega) (by omega) hdiff
    rw [hq0, mul_zero] at hdiff; linarith
  refine ⟨hA, hB, hC, hsub_nd C A hne_CA, hsub_nd C B hne_CB, hsub_nd B A hne_BA, ?_⟩
  intro ⟨q, hq⟩
  have hAeq := Int.emod_add_mul_ediv A (D : ℤ)
  have hBeq := Int.emod_add_mul_ediv B (D : ℤ)
  have hCeq := Int.emod_add_mul_ediv C (D : ℤ)
  have hsum : A % (D : ℤ) + B % (D : ℤ) - C % (D : ℤ) =
      (D : ℤ) * (q - A / D - B / D + C / D) := by linarith
  have hlo : 0 < A % (D : ℤ) + B % (D : ℤ) - C % (D : ℤ) := by omega
  have hhi : A % (D : ℤ) + B % (D : ℤ) - C % (D : ℤ) < D := by omega
  have hq0 := int_mul_eq_zero_of_abs_lt (by omega) (by omega) (by omega) hsum
  rw [hq0, mul_zero] at hsum; linarith

private lemma half_int_of_dvd_two {D : ℕ} (hD : 0 < D) {X : ℤ}
    (h2 : (D : ℤ) ∣ 2 * X) (h1 : ¬ ((D : ℤ) ∣ X)) :
    ∃ k : ℤ, (X : ℚ) / (D : ℚ) = (k : ℚ) + 1 / 2 := by
  obtain ⟨m, hm⟩ := h2
  have hodd : m % 2 = 1 := by
    have h01 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
    have h02 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
    by_contra hne
    have heven : m % 2 = 0 := by omega
    have hdiv := Int.emod_add_mul_ediv m 2
    rw [heven, zero_add] at hdiv
    apply h1
    refine ⟨m / 2, ?_⟩
    rw [← hdiv] at hm
    linarith
  refine ⟨m / 2, ?_⟩
  have hdiv := Int.emod_add_mul_ediv m 2
  rw [hodd] at hdiv
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hmQ : 2 * (X : ℚ) = (D : ℚ) * (m : ℚ) := by exact_mod_cast hm
  have hdivQ : 1 + 2 * ((m / 2 : ℤ) : ℚ) = (m : ℚ) := by exact_mod_cast hdiv
  rw [← hdivQ] at hmQ
  field_simp [hDne]
  linarith

private lemma alg_dihedral_base {a b c : ℚ}
    (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n)
    (hca : ∀ n : ℤ, c - a ≠ n) (hcb : ∀ n : ℤ, c - b ≠ n)
    (hc_half : ∃ kc : ℤ, c = (kc : ℚ) + 1 / 2)
    (hab_int : ∃ kab : ℤ, a + b = (kab : ℚ)) :
    AllHypergeomAlg a b c := by
  obtain ⟨kc, hkc⟩ := hc_half
  obtain ⟨kab, hkab⟩ := hab_int
  have ha0 : a ≠ 0 := ha 0
  have hbase : AllHypergeomAlg a (-a) (1 / 2) := allHypergeomAlg_dihedral a ha0
  apply shift_int ha hb hca hcb 0 (-kab) (-kc)
  have e1 : a + (0 : ℤ) = a := by simp
  have e2 : b + ((-kab : ℤ) : ℚ) = -a := by push_cast; linarith
  have e3 : c + ((-kc : ℤ) : ℚ) = 1 / 2 := by push_cast; linarith
  rw [e1, e2, e3]
  exact hbase

private lemma alg_dihedral_from_dvd {D : ℕ} {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces D A B C)
    (hdih : ((D : ℤ) ∣ 2 * C ∧ (D : ℤ) ∣ 2 * (B - A)) ∨
            ((D : ℤ) ∣ 2 * C ∧ (D : ℤ) ∣ 2 * (A + B - C)) ∨
            ((D : ℤ) ∣ 2 * (B - A) ∧ (D : ℤ) ∣ 2 * (A + B - C))) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDpos : 0 < D := by have := hI.1; omega
  obtain ⟨hA, hB, hC, hCA, hCB, hBA, hABC⟩ := interlacing_non_integrality hI
  let a : ℚ := (A : ℚ) / (D : ℚ)
  let b : ℚ := (B : ℚ) / (D : ℚ)
  let c : ℚ := (C : ℚ) / (D : ℚ)
  have hne_a : ∀ n : ℤ, a ≠ n := rat_ne_int_of_not_dvd hDpos hA
  have hne_b : ∀ n : ℤ, b ≠ n := rat_ne_int_of_not_dvd hDpos hB
  have hne_c : ∀ n : ℤ, c ≠ n := rat_ne_int_of_not_dvd hDpos hC
  have hne_ca : ∀ n : ℤ, c - a ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hDpos hCA n using 1; dsimp [a, c]; push_cast; ring
  have hne_cb : ∀ n : ℤ, c - b ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hDpos hCB n using 1; dsimp [b, c]; push_cast; ring
  have hne_ba : ∀ n : ℤ, b - a ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hDpos hBA n using 1; dsimp [a, b]; push_cast; ring
  have hne_abc : ∀ n : ℤ, a + b - c ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hDpos hABC n using 1; dsimp [a, b, c]; push_cast; ring
  change AllHypergeomAlg a b c
  rcases hdih with ⟨h2C, h2BA⟩ | ⟨h2C, h2ABC⟩ | ⟨h2BA, h2ABC⟩
  · -- Branch 1: 1-c ∈ 1/2+ℤ and b-a ∈ 1/2+ℤ → reflect_one_sub then invert_x
    obtain ⟨kc, hkc⟩ := half_int_of_dvd_two hDpos h2C hC
    obtain ⟨kba, hkba⟩ := half_int_of_dvd_two hDpos h2BA hBA
    have hba_eq : b - a = (kba : ℚ) + 1 / 2 := by
      dsimp [a, b]; rw [← sub_div]; exact_mod_cast hkba
    apply reflect_one_sub; apply invert_x
    have e1 : a + 1 - (a + b + 1 - c) = c - b := by ring
    rw [e1]
    refine alg_dihedral_base hne_a hne_cb ?_ ?_ ?_ ?_
    · intro n he; exact hne_b (1 - n) (by push_cast; linarith)
    · intro n he; exact hne_ca (1 - n) (by push_cast; linarith)
    · refine ⟨-kba, ?_⟩; push_cast; linarith
    · refine ⟨kc - kba, ?_⟩; push_cast; linarith
  · -- Branch 2: 1-c ∈ 1/2+ℤ and a+b-c ∈ 1/2+ℤ → direct!
    obtain ⟨kc, hkc⟩ := half_int_of_dvd_two hDpos h2C hC
    obtain ⟨kabc, hkabc⟩ := half_int_of_dvd_two hDpos h2ABC hABC
    have habc_eq : a + b - c = (kabc : ℚ) + 1 / 2 := by
      dsimp [a, b, c]; rw [← add_div, ← sub_div]; exact_mod_cast hkabc
    exact alg_dihedral_base hne_a hne_b hne_ca hne_cb ⟨kc, hkc⟩
      ⟨kc + kabc + 1, by push_cast; linarith⟩
  · -- Branch 3: b-a ∈ 1/2+ℤ and a+b-c ∈ 1/2+ℤ → invert_x!
    obtain ⟨kba, hkba⟩ := half_int_of_dvd_two hDpos h2BA hBA
    obtain ⟨kabc, hkabc⟩ := half_int_of_dvd_two hDpos h2ABC hABC
    have hba_eq : b - a = (kba : ℚ) + 1 / 2 := by
      dsimp [a, b]; rw [← sub_div]; exact_mod_cast hkba
    have habc_eq : a + b - c = (kabc : ℚ) + 1 / 2 := by
      dsimp [a, b, c]; rw [← add_div, ← sub_div]; exact_mod_cast hkabc
    apply invert_x
    refine alg_dihedral_base hne_a ?_ ?_ ?_ ?_ ?_
    · intro n he; exact hne_ca (1 - n) (by push_cast; linarith)
    · intro n he; exact hne_b (1 - n) (by push_cast; linarith)
    · intro n he; exact hne_cb n (by linarith)
    · refine ⟨-kba, ?_⟩; push_cast; linarith
    · refine ⟨kabc - kba + 1, ?_⟩; push_cast; linarith

/-! ### Step 2: CRT Lift from `D` to `120` in the Platonic Case -/

private lemma factor_120_part : ∀ D : ℕ, 0 < D →
    ∃ D₁ D₂ : ℕ, D = D₁ * D₂ ∧ 0 < D₂ ∧ Nat.Coprime 120 D₂ ∧
      (∀ k : ℕ, Nat.Coprime k 120 → Nat.Coprime k D₁) := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hD
    by_cases h2 : 2 ∣ D
    · obtain ⟨d, rfl⟩ := h2
      have hd_pos : 0 < d := by omega
      obtain ⟨d₁, d₂, heq, hd2, hcop, hlift⟩ := ih d (by omega) hd_pos
      refine ⟨2 * d₁, d₂, by rw [heq]; ring, hd2, hcop, fun k hk => ?_⟩
      have hk2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 120) hk
      exact hk2.mul_right (hlift k hk)
    · by_cases h3 : 3 ∣ D
      · obtain ⟨d, rfl⟩ := h3
        have hd_pos : 0 < d := by omega
        obtain ⟨d₁, d₂, heq, hd2, hcop, hlift⟩ := ih d (by omega) hd_pos
        refine ⟨3 * d₁, d₂, by rw [heq]; ring, hd2, hcop, fun k hk => ?_⟩
        have hk3 : Nat.Coprime k 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 120) hk
        exact hk3.mul_right (hlift k hk)
      · by_cases h5 : 5 ∣ D
        · obtain ⟨d, rfl⟩ := h5
          have hd_pos : 0 < d := by omega
          obtain ⟨d₁, d₂, heq, hd2, hcop, hlift⟩ := ih d (by omega) hd_pos
          refine ⟨5 * d₁, d₂, by rw [heq]; ring, hd2, hcop, fun k hk => ?_⟩
          have hk5 : Nat.Coprime k 5 := Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 120) hk
          exact hk5.mul_right (hlift k hk)
        · refine ⟨1, D, (one_mul D).symm, hD, ?_, fun k _ => Nat.coprime_one_right k⟩
          have hc2 : Nat.Coprime 2 D := (Nat.prime_two.coprime_iff_not_dvd).mpr h2
          have hc3 : Nat.Coprime 3 D := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
          have hc5 : Nat.Coprime 5 D := (Nat.prime_five.coprime_iff_not_dvd).mpr h5
          have h120 : (120 : ℕ) = 2 * 2 * 2 * 3 * 5 := by decide
          rw [h120]
          exact (((hc2.mul_left hc2).mul_left hc2).mul_left hc3).mul_left hc5

private lemma lift_coprime_120 {D : ℕ} (hD : 0 < D) {k : ℕ} (hk : Nat.Coprime k 120) :
    ∃ k' : ℕ, Nat.Coprime k' D ∧ k' % 120 = k % 120 := by
  obtain ⟨D₁, D₂, hD_eq, hD2_pos, hcop, hlift⟩ := factor_120_part D hD
  have hbez : (1 : ℤ) = (120 : ℤ) * Nat.gcdA 120 D₂ + (D₂ : ℤ) * Nat.gcdB 120 D₂ := by
    have := Nat.gcd_eq_gcd_ab 120 D₂
    rw [hcop.gcd_eq_one] at this
    exact_mod_cast this
  let x : ℤ := (k : ℤ) + 120 * ((1 - (k : ℤ)) * Nat.gcdA 120 D₂)
  let M : ℤ := 120 * (D₂ : ℤ)
  have hMpos : 0 < M := by positivity
  let k' : ℕ := (x % M).toNat
  have hk'_eq : (k' : ℤ) = x % M := Int.toNat_of_nonneg (Int.emod_nonneg x hMpos.ne')
  have hdivM := Int.emod_add_mul_ediv x M
  have hmod120Z : (k' : ℤ) % 120 = (k : ℤ) % 120 := by
    have hdvd : (120 : ℤ) ∣ ((k' : ℤ) - (k : ℤ)) := by
      refine ⟨(1 - (k : ℤ)) * Nat.gcdA 120 D₂ - (D₂ : ℤ) * (x / M), ?_⟩
      dsimp only [x, M] at hdivM ⊢; linarith
    obtain ⟨q, hq⟩ := hdvd
    have : (k' : ℤ) = (k : ℤ) + 120 * q := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hmod120 : k' % 120 = k % 120 := by exact_mod_cast hmod120Z
  have hmodD2Z : (k' : ℤ) % (D₂ : ℤ) = 1 % (D₂ : ℤ) := by
    have hdvd : (D₂ : ℤ) ∣ ((k' : ℤ) - 1) := by
      refine ⟨-((1 - (k : ℤ)) * Nat.gcdB 120 D₂) - 120 * (x / M), ?_⟩
      dsimp only [x, M] at hdivM ⊢
      linear_combination hk'_eq + hdivM - (1 - (k : ℤ)) * hbez
    obtain ⟨q, hq⟩ := hdvd
    have : (k' : ℤ) = 1 + (D₂ : ℤ) * q := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hk'_120 : Nat.Coprime k' 120 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod120, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hk
  have hk'_D1 : Nat.Coprime k' D₁ := hlift k' hk'_120
  have hk'_D2 : Nat.Coprime k' D₂ := by
    have hmodD2 : k' % D₂ = 1 % D₂ := by exact_mod_cast hmodD2Z
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmodD2, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.coprime_one_left D₂
  exact ⟨k', hD_eq ▸ hk'_D1.mul_right hk'_D2, hmod120⟩

private lemma interlace_to_120 {D : ℕ} {A B C A' B' C' : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces D A B C)
    (hA' : (D : ℤ) * A' = 120 * A)
    (hB' : (D : ℤ) * B' = 120 * B)
    (hC' : (D : ℤ) * C' = 120 * C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 A' B' C' := by
  have hDpos : 0 < D := by have := hI.1; omega
  have hnd : ∀ X X' : ℤ, (D : ℤ) * X' = 120 * X → ¬ ((D : ℤ) ∣ X) → ¬ ((120 : ℤ) ∣ X') := by
    intro X X' hmul hX ⟨q, hq⟩
    apply hX; refine ⟨q, ?_⟩; nlinarith
  refine ⟨by decide, hnd A A' hA' hI.2.1, hnd B B' hB' hI.2.2.1, hnd C C' hC' hI.2.2.2.1, ?_⟩
  intro k hk
  obtain ⟨k', hk'D, hmod⟩ := lift_coprime_120 hDpos hk
  have hscale : ∀ X X' : ℤ, (D : ℤ) * X' = 120 * X →
      120 * ((k' * X) % (D : ℤ)) = (D : ℤ) * ((k * X') % 120) := by
    intro X X' hmul
    have h1 : 120 * ((k' * X) % (D : ℤ)) = (120 * (k' * X)) % (120 * (D : ℤ)) :=
      (Int.mul_emod_mul_of_pos (k' * X) (D : ℤ) (by norm_num : (0 : ℤ) < 120)).symm
    have h2 : (D : ℤ) * ((k' * X') % 120) = ((D : ℤ) * (k' * X')) % ((D : ℤ) * 120) :=
      (Int.mul_emod_mul_of_pos (k' * X') 120 (by omega : (0 : ℤ) < D)).symm
    have h3 : 120 * ((k' : ℤ) * X) = (D : ℤ) * ((k' : ℤ) * X') := by linear_combination -(k' : ℤ) * hmul
    have h4 : (120 : ℤ) * (D : ℤ) = (D : ℤ) * 120 := mul_comm _ _
    have h5 : ((k' : ℤ) * X') % 120 = ((k : ℤ) * X') % 120 := by
      have hmZ : (k' : ℤ) % 120 = (k : ℤ) % 120 := by exact_mod_cast hmod
      rw [Int.mul_emod, hmZ, ← Int.mul_emod]
    rw [h1, h3, h4, ← h2, h5]
  have hI' := hI.2.2.2.2 k' hk'D
  have sA := hscale A A' hA'
  have sB := hscale B B' hB'
  have sC := hscale C C' hC'
  have hDposZ : (0 : ℤ) < (D : ℤ) := by omega
  simp only [Nat.cast_ofNat]
  constructor
  · have : (D : ℤ) * min ((k * A') % 120) ((k * B') % 120) < (D : ℤ) * ((k * C') % 120) := by
      rcases le_total ((k * A') % 120) ((k * B') % 120) with h | h
      · rw [min_eq_left h]; rw [min_lt_iff] at hI'; rcases hI'.1 with h1 | h1 <;> nlinarith
      · rw [min_eq_right h]; rw [min_lt_iff] at hI'; rcases hI'.1 with h1 | h1 <;> nlinarith
    nlinarith
  · have : (D : ℤ) * ((k * C') % 120) < (D : ℤ) * max ((k * A') % 120) ((k * B') % 120) := by
      rcases le_total ((k * A') % 120) ((k * B') % 120) with h | h
      · rw [max_eq_right h]; rw [lt_max_iff] at hI'; rcases hI'.2 with h1 | h1 <;> nlinarith
      · rw [max_eq_left h]; rw [lt_max_iff] at hI'; rcases hI'.2 with h1 | h1 <;> nlinarith
    nlinarith

/-! ### Step 3: Kummer Normalization on `ℤ / 120 ℤ` and 70-Case Finite Dispatch -/

private def Alg120 (A B C : ℤ) : Prop :=
  AllHypergeomAlg ((A : ℚ) / 120) ((B : ℚ) / 120) ((C : ℚ) / 120)

private def mod120 (X : ℤ) : ℕ := (X % 120).toNat

private def dist120 (X : ℤ) : ℕ := min (mod120 X) (120 - mod120 X)

private lemma mod120_lt (X : ℤ) : mod120 X < 120 := by
  dsimp only [mod120]
  have h1 := Int.emod_nonneg X (by norm_num : (120 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos X (by norm_num : (0 : ℤ) < 120)
  omega

private lemma mod120_eq (X : ℤ) : (mod120 X : ℤ) = X % 120 :=
  Int.toNat_of_nonneg (Int.emod_nonneg X (by norm_num : (120 : ℤ) ≠ 0))

private lemma mod120_neg {X : ℤ} (hnd : ¬ ((120 : ℤ) ∣ X)) :
    mod120 (-X) = 120 - mod120 X := by
  have h1 := mod120_eq X
  have h2 := mod120_eq (-X)
  have hlt1 := mod120_lt X
  have hlt2 := mod120_lt (-X)
  have hpos : 0 < X % 120 := lt_of_le_of_ne (Int.emod_nonneg _ (by norm_num))
    (fun e => hnd (Int.dvd_of_emod_eq_zero e.symm))
  have hsum : (X % 120 + (-X) % 120) % 120 = 0 := by
    rw [← Int.add_emod]; simp
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsum
  omega

private lemma dist120_neg {X : ℤ} (hnd : ¬ ((120 : ℤ) ∣ X)) : dist120 (-X) = dist120 X := by
  dsimp only [dist120]; rw [mod120_neg hnd]
  have hlt := mod120_lt X
  have hpos : 0 < mod120 X := by
    have := mod120_eq X
    have h0 := lt_of_le_of_ne (Int.emod_nonneg X (by norm_num)) (fun e => hnd (Int.dvd_of_emod_eq_zero e.symm))
    omega
  omega

private lemma dist120_add_120 (X : ℤ) : dist120 (X + 120) = dist120 X := by
  dsimp only [dist120, mod120]; rw [Int.add_emod_right]

private lemma dist120_sub_120 (X : ℤ) : dist120 (X - 120) = dist120 X := by
  dsimp only [dist120, mod120]; rw [Int.sub_emod_right]

private lemma dist120_mem_of_order_le5 {X : ℤ} (hnd : ¬ ((120 : ℤ) ∣ X))
    (hm : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (120 : ℤ) ∣ (m : ℤ) * X) :
    dist120 X ∈ ([24, 30, 40, 48, 60] : List ℕ) := by
  obtain ⟨m, hm1, hm5, ⟨q, hq⟩⟩ := hm
  have hX := mod120_eq X
  have hlt := mod120_lt X
  have hpos : 0 < mod120 X := by
    have h0 := lt_of_le_of_ne (Int.emod_nonneg X (by norm_num)) (fun e => hnd (Int.dvd_of_emod_eq_zero e.symm))
    omega
  have hdiv := Int.emod_add_mul_ediv X 120
  have hmul : (120 : ℤ) ∣ (m : ℤ) * (mod120 X : ℤ) := by
    refine ⟨q - (m : ℤ) * (X / 120), ?_⟩
    rw [hX]; nlinarith
  obtain ⟨r, hr⟩ := hmul
  dsimp only [dist120]
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

-- Interlacing preservation under the 5 Kummer generators mod 120
private lemma hkpos120 {k : ℕ} (hk : Nat.Coprime k 120) {X : ℤ} (hX : ¬ ((120 : ℤ) ∣ X)) :
    0 < ((k : ℤ) * X) % 120 ∧ ((k : ℤ) * X) % 120 < 120 := by
  have hge := Int.emod_nonneg ((k : ℤ) * X) (by norm_num : (120 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos ((k : ℤ) * X) (by norm_num : (0 : ℤ) < 120)
  refine ⟨lt_of_le_of_ne hge (fun e => hX ?_), hlt⟩
  have hdvd : (120 : ℤ) ∣ (k : ℤ) * X := Int.dvd_of_emod_eq_zero e.symm
  have hcZ : IsCoprime (120 : ℤ) (k : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      change Int.gcd ((120 : ℕ) : ℤ) (k : ℤ) = 1
      rw [Int.gcd_natCast_natCast]; exact hk.symm)
  exact hcZ.dvd_of_dvd_mul_left hdvd

private lemma interlace120_symm {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 B A C := by
  refine ⟨hI.1, hI.2.2.1, hI.2.1, hI.2.2.2.1, fun k hk => ?_⟩
  simpa [min_comm, max_comm] using hI.2.2.2.2 k hk

private lemma interlace120_reflect {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 A B (A + B + 120 - C) := by
  obtain ⟨hA, hB, hC, _, _, _, hABC⟩ := interlacing_non_integrality hI
  simp only [Nat.cast_ofNat] at hA hB hC hABC
  have hC' : ¬ (((120 : ℕ) : ℤ) ∣ (A + B + 120 - C)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hABC ⟨q - 1, by linarith⟩
  refine ⟨hI.1, by simpa using hA, by simpa using hB, hC', fun k hk => ?_⟩
  have h := hI.2.2.2.2 k hk
  simp only [Nat.cast_ofNat] at h ⊢
  have ha := hkpos120 hk hA; have hb := hkpos120 hk hB; have hc := hkpos120 hk hC
  have heq : ((k : ℤ) * (A + B + 120 - C)) % 120 = (k * A) % 120 + (k * B) % 120 - (k * C) % 120 := by
    have h1 : (k : ℤ) * (A + B + 120 - C) = (k * A + k * B - k * C) + 120 * k := by ring
    rw [h1, Int.add_mul_emod_self_left]
    have hdivA := Int.emod_add_mul_ediv (k * A) 120
    have hdivB := Int.emod_add_mul_ediv (k * B) 120
    have hdivC := Int.emod_add_mul_ediv (k * C) 120
    have hsum : (k : ℤ) * A + k * B - k * C =
        ((k * A) % 120 + (k * B) % 120 - (k * C) % 120) +
        120 * ((k * A) / 120 + (k * B) / 120 - (k * C) / 120) := by linarith
    rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [heq]; omega

private lemma interlace120_invert {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 A (A + 120 - C) (A + 120 - B) := by
  obtain ⟨hA, hB, hC, hCA, _, hBA, _⟩ := interlacing_non_integrality hI
  simp only [Nat.cast_ofNat] at hA hB hC hCA hBA
  have h1 : ¬ (((120 : ℕ) : ℤ) ∣ (A + 120 - C)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hCA ⟨1 - q, by linarith⟩
  have h2 : ¬ (((120 : ℕ) : ℤ) ∣ (A + 120 - B)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hBA ⟨1 - q, by linarith⟩
  refine ⟨hI.1, by simpa using hA, h1, h2, fun k hk => ?_⟩
  have h := hI.2.2.2.2 k hk
  simp only [Nat.cast_ofNat] at h ⊢
  have ha := hkpos120 hk hA; have hb := hkpos120 hk hB; have hc := hkpos120 hk hC
  have hsub : ∀ Y : ℤ, ((k : ℤ) * A) % 120 ≠ ((k : ℤ) * Y) % 120 →
      ((k : ℤ) * (A + 120 - Y)) % 120 =
      if (k * Y) % 120 < (k * A) % 120 then (k * A) % 120 - (k * Y) % 120
      else 120 + (k * A) % 120 - (k * Y) % 120 := by
    intro Y hne
    have hdivA := Int.emod_add_mul_ediv (k * A) 120
    have hdivY := Int.emod_add_mul_ediv (k * Y) 120
    have hY0 := Int.emod_nonneg (k * Y) (by norm_num : (120 : ℤ) ≠ 0)
    have hY1 := Int.emod_lt_of_pos (k * Y) (by norm_num : (0 : ℤ) < 120)
    split_ifs with hlt
    · have hs : (k : ℤ) * (A + 120 - Y) =
          ((k * A) % 120 - (k * Y) % 120) + 120 * (k + (k * A) / 120 - (k * Y) / 120) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hs : (k : ℤ) * (A + 120 - Y) =
          (120 + (k * A) % 120 - (k * Y) % 120) + 120 * (k - 1 + (k * A) / 120 - (k * Y) / 120) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hsub C (by omega), hsub B (by omega)]
  split_ifs <;> omega

private lemma interlace120_gauge0 {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 (A + 120 - C) (B + 120 - C) (240 - C) := by
  obtain ⟨hA, hB, hC, hCA, hCB, _, _⟩ := interlacing_non_integrality hI
  simp only [Nat.cast_ofNat] at hA hB hC hCA hCB
  have h1 : ¬ (((120 : ℕ) : ℤ) ∣ (A + 120 - C)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hCA ⟨1 - q, by linarith⟩
  have h2 : ¬ (((120 : ℕ) : ℤ) ∣ (B + 120 - C)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hCB ⟨1 - q, by linarith⟩
  have h3 : ¬ (((120 : ℕ) : ℤ) ∣ (240 - C)) := by
    simp only [Nat.cast_ofNat]; intro ⟨q, hq⟩; exact hC ⟨2 - q, by linarith⟩
  refine ⟨hI.1, h1, h2, h3, fun k hk => ?_⟩
  have h := hI.2.2.2.2 k hk
  simp only [Nat.cast_ofNat] at h ⊢
  have ha := hkpos120 hk hA; have hb := hkpos120 hk hB; have hc := hkpos120 hk hC
  have hsub : ∀ X : ℤ, ((k : ℤ) * X) % 120 ≠ ((k : ℤ) * C) % 120 →
      ((k : ℤ) * (X + 120 - C)) % 120 =
      if (k * C) % 120 < (k * X) % 120 then (k * X) % 120 - (k * C) % 120
      else 120 + (k * X) % 120 - (k * C) % 120 := by
    intro X hne
    have hdivX := Int.emod_add_mul_ediv (k * X) 120
    have hdivC := Int.emod_add_mul_ediv (k * C) 120
    have hX0 := Int.emod_nonneg (k * X) (by norm_num : (120 : ℤ) ≠ 0)
    have hX1 := Int.emod_lt_of_pos (k * X) (by norm_num : (0 : ℤ) < 120)
    split_ifs with hlt
    · have hs : (k : ℤ) * (X + 120 - C) =
          ((k * X) % 120 - (k * C) % 120) + 120 * (k + (k * X) / 120 - (k * C) / 120) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hs : (k : ℤ) * (X + 120 - C) =
          (120 + (k * X) % 120 - (k * C) % 120) + 120 * (k - 1 + (k * X) / 120 - (k * C) / 120) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hneg : ((k : ℤ) * (240 - C)) % 120 = 120 - (k * C) % 120 := by
    have hdivC := Int.emod_add_mul_ediv (k * C) 120
    have hs : (k : ℤ) * (240 - C) = (120 - (k * C) % 120) + 120 * (2 * k - 1 - (k * C) / 120) := by linarith
    rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hsub A (by omega), hsub B (by omega), hneg]
  split_ifs <;> omega

private lemma interlace120_gauge1 {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C) :
    PCurvatureLinearODE.HypergeomInterlaces 120 (C - A) (C - B) C := by
  obtain ⟨hA, hB, hC, hCA, hCB, _, _⟩ := interlacing_non_integrality hI
  refine ⟨hI.1, hCA, hCB, hC, fun k hk => ?_⟩
  simp only [Nat.cast_ofNat] at hA hB hC
  have h := hI.2.2.2.2 k hk
  simp only [Nat.cast_ofNat] at h ⊢
  have ha := hkpos120 hk hA; have hb := hkpos120 hk hB; have hc := hkpos120 hk hC
  have hsub : ∀ X : ℤ, ((k : ℤ) * C) % 120 ≠ ((k : ℤ) * X) % 120 →
      ((k : ℤ) * (C - X)) % 120 =
      if (k * X) % 120 < (k * C) % 120 then (k * C) % 120 - (k * X) % 120
      else 120 + (k * C) % 120 - (k * X) % 120 := by
    intro X hne
    have hdivX := Int.emod_add_mul_ediv (k * X) 120
    have hdivC := Int.emod_add_mul_ediv (k * C) 120
    have hX0 := Int.emod_nonneg (k * X) (by norm_num : (120 : ℤ) ≠ 0)
    have hX1 := Int.emod_lt_of_pos (k * X) (by norm_num : (0 : ℤ) < 120)
    split_ifs with hlt
    · have hs : (k : ℤ) * (C - X) =
          ((k * C) % 120 - (k * X) % 120) + 120 * ((k * C) / 120 - (k * X) / 120) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hs : (k : ℤ) * (C - X) =
          (120 + (k * C) % 120 - (k * X) % 120) + 120 * ((k * C) / 120 - (k * X) / 120 - 1) := by linarith
      rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hsub A (by omega), hsub B (by omega)]
  split_ifs <;> omega

private lemma alg120_symm {A B C : ℤ} (h : Alg120 B A C) : Alg120 A B C := symm_ab h

private lemma alg120_reflect {A B C : ℤ} (h : Alg120 A B (A + B + 120 - C)) : Alg120 A B C := by
  unfold Alg120 at h ⊢
  apply reflect_one_sub
  convert h using 1; push_cast; ring

private lemma alg120_invert {A B C : ℤ} (h : Alg120 A (A + 120 - C) (A + 120 - B)) : Alg120 A B C := by
  unfold Alg120 at h ⊢
  apply invert_x
  convert h using 1 <;> (push_cast; ring)

private lemma alg120_gauge0 {A B C : ℤ} (h : Alg120 (A + 120 - C) (B + 120 - C) (240 - C)) : Alg120 A B C := by
  unfold Alg120 at h ⊢
  apply gauge_zero
  convert h using 1 <;> (push_cast; ring)

private lemma alg120_gauge1 {A B C : ℤ} (h : Alg120 (C - A) (C - B) C) : Alg120 A B C := by
  unfold Alg120 at h ⊢
  apply gauge_one
  convert h using 1 <;> (push_cast; ring)

private lemma alg120_mod {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C)
    (h : Alg120 (mod120 A) (mod120 B) (mod120 C)) : Alg120 A B C := by
  obtain ⟨hA, hB, _, hCA, hCB, _, _⟩ := interlacing_non_integrality hI
  have hD : (0 : ℕ) < 120 := by decide
  have hne_a : ∀ n : ℤ, (A : ℚ) / 120 ≠ n := by simpa using rat_ne_int_of_not_dvd hD hA
  have hne_b : ∀ n : ℤ, (B : ℚ) / 120 ≠ n := by simpa using rat_ne_int_of_not_dvd hD hB
  have hne_ca : ∀ n : ℤ, (C : ℚ) / 120 - (A : ℚ) / 120 ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hD hCA n using 1; push_cast; ring
  have hne_cb : ∀ n : ℤ, (C : ℚ) / 120 - (B : ℚ) / 120 ≠ n := by
    intro n; convert rat_ne_int_of_not_dvd hD hCB n using 1; push_cast; ring
  unfold Alg120 at h ⊢
  apply shift_int hne_a hne_b hne_ca hne_cb (-(A / 120)) (-(B / 120)) (-(C / 120))
  have hdiv : ∀ X : ℤ, (X : ℚ) / 120 + ((-(X / 120) : ℤ) : ℚ) = ((mod120 X : ℤ) : ℚ) / 120 := by
    intro X
    have hd := Int.emod_add_mul_ediv X 120
    rw [← mod120_eq X] at hd
    have hdQ : ((mod120 X : ℤ) : ℚ) + 120 * ((X / 120 : ℤ) : ℚ) = (X : ℚ) := by exact_mod_cast hd
    rw [Int.cast_neg]; linarith
  rw [hdiv A, hdiv B, hdiv C]
  exact h

-- Decidable 4-unit interlacing filter and 70-case classification
private def ok120 (a b c : ℕ) : Bool :=
  a != 0 && b != 0 && c != 0 &&
  ([1, 7, 11, 13].all fun k =>
    let ka := (k * a) % 120
    let kb := (k * b) % 120
    let kc := (k * c) % 120
    min ka kb < kc && kc < max ka kb)

private def platonicNormalizedList : List (ℕ × ℕ × ℕ) :=
  [(50, 110, 80), (110, 50, 80), (60, 100, 80), (55, 115, 90), (115, 55, 90),
   (70, 110, 90), (58, 118, 96), (118, 58, 96), (46, 106, 80), (106, 46, 80),
   (54, 114, 96), (114, 54, 96), (68, 108, 96), (116, 44, 80), (76, 116, 96),
   (64, 112, 96), (52, 100, 80), (84, 108, 96), (108, 36, 72)]

private lemma finite_norm_classify :
    ∀ d₁ ∈ ([24, 30, 40, 48, 60] : List ℕ),
    ∀ d₂ ∈ ([24, 30, 40, 48, 60] : List ℕ),
    ∀ d₃ ∈ ([24, 30, 40, 48, 60] : List ℕ),
    d₁ ≤ d₂ → d₂ ≤ d₃ →
    ∀ eps ∈ ([0, 1] : List ℕ),
    let c0 := 120 - d₁
    let rhs := (240 + d₃ - d₁ - d₂) % 120
    rhs % 2 = 0 →
    let b0 := (rhs / 2 + 60 * eps) % 120
    let a0 := (b0 + 120 - d₃) % 120
    ok120 a0 b0 c0 = true →
    (d₂ = 60 ∧ d₃ = 60) ∨ (a0, b0, c0) ∈ platonicNormalizedList := by
  decide

private lemma alg120_of_mem_platonic {a0 b0 c0 : ℕ}
    (hmem : (a0, b0, c0) ∈ platonicNormalizedList) :
    Alg120 (a0 : ℤ) (b0 : ℤ) (c0 : ℤ) := by
  simp only [platonicNormalizedList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · unfold Alg120; convert alg_canon01 using 1 <;> norm_num
  · unfold Alg120; apply symm_ab; convert alg_canon01 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon02 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon03 using 1 <;> norm_num
  · unfold Alg120; apply symm_ab; convert alg_canon03 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon04 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon05 using 1 <;> norm_num
  · unfold Alg120; apply symm_ab; convert alg_canon05 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon06 using 1 <;> norm_num
  · unfold Alg120; apply symm_ab; convert alg_canon06 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon07 using 1 <;> norm_num
  · unfold Alg120; apply symm_ab; convert alg_canon07 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon08 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon09 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon10 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon11 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon12 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon13 using 1 <;> norm_num
  · unfold Alg120; convert alg_canon14 using 1 <;> norm_num

private lemma alg120_normalized {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C)
    (hd1 : dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd2 : dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd3 : dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (h12 : dist120 (-C) ≤ dist120 (C - A - B))
    (h23 : dist120 (C - A - B) ≤ dist120 (B - A))
    (hs1 : mod120 (-C) ≤ 60)
    (hs2 : mod120 (C - A - B) ≤ 60)
    (hs3 : mod120 (B - A) ≤ 60) :
    Alg120 A B C := by
  let d₁ := dist120 (-C)
  let d₂ := dist120 (C - A - B)
  let d₃ := dist120 (B - A)
  have hm1 : mod120 (-C) = d₁ := by dsimp [d₁, dist120]; omega
  have hm2 : mod120 (C - A - B) = d₂ := by dsimp [d₂, dist120]; omega
  have hm3 : mod120 (B - A) = d₃ := by dsimp [d₃, dist120]; omega
  let a0 := mod120 A
  let b0 := mod120 B
  let c0 := mod120 C
  have ha0_lt := mod120_lt A
  have hb0_lt := mod120_lt B
  have hc0_lt := mod120_lt C
  obtain ⟨hA, hB, hC, _, _, _, _⟩ := interlacing_non_integrality hI
  have ha0_pos : 0 < a0 := by
    have := mod120_eq A
    have h0 := lt_of_le_of_ne (Int.emod_nonneg A (by norm_num)) (fun e => hA (Int.dvd_of_emod_eq_zero e.symm))
    omega
  have hb0_pos : 0 < b0 := by
    have := mod120_eq B
    have h0 := lt_of_le_of_ne (Int.emod_nonneg B (by norm_num)) (fun e => hB (Int.dvd_of_emod_eq_zero e.symm))
    omega
  have hc0_pos : 0 < c0 := by
    have := mod120_eq C
    have h0 := lt_of_le_of_ne (Int.emod_nonneg C (by norm_num)) (fun e => hC (Int.dvd_of_emod_eq_zero e.symm))
    omega
  have hc0_eq : c0 = 120 - d₁ := by
    have := mod120_neg hC; dsimp only [c0]; omega
  -- Congruences linking a0, b0, c0 with d1, d2, d3
  have hrel2 : ((c0 : ℤ) - (a0 : ℤ) - (b0 : ℤ)) % 120 = (d₂ : ℤ) := by
    have h1 := mod120_eq (C - A - B)
    rw [hm2] at h1
    rw [h1]
    have eA := Int.emod_add_mul_ediv A 120
    have eB := Int.emod_add_mul_ediv B 120
    have eC := Int.emod_add_mul_ediv C 120
    rw [← mod120_eq A] at eA; rw [← mod120_eq B] at eB; rw [← mod120_eq C] at eC
    have hs : C - A - B = ((c0 : ℤ) - a0 - b0) + 120 * (C / 120 - A / 120 - B / 120) := by
      dsimp only [a0, b0, c0]; linarith
    rw [hs, Int.add_mul_emod_self_left]
  have hrel3 : ((b0 : ℤ) - (a0 : ℤ)) % 120 = (d₃ : ℤ) := by
    have h1 := mod120_eq (B - A)
    rw [hm3] at h1
    rw [h1]
    have eA := Int.emod_add_mul_ediv A 120
    have eB := Int.emod_add_mul_ediv B 120
    rw [← mod120_eq A] at eA; rw [← mod120_eq B] at eB
    have hs : B - A = ((b0 : ℤ) - a0) + 120 * (B / 120 - A / 120) := by
      dsimp only [a0, b0]; linarith
    rw [hs, Int.add_mul_emod_self_left]
  have hd1_le : d₁ ≤ 60 := by omega
  have hd2_le : d₂ ≤ 60 := by omega
  have hd3_le : d₃ ≤ 60 := by omega
  -- From hrel2 and hrel3, compute a0 and b0 in terms of rhs := (240 + d₃ - d₁ - d₂) % 120
  let rhs := (240 + d₃ - d₁ - d₂) % 120
  have ha0_eq : a0 = (b0 + 120 - d₃) % 120 := by
    have hq := Int.emod_add_mul_ediv ((b0 : ℤ) - a0) 120
    rw [hrel3] at hq
    omega
  have h2b : (2 * b0) % 120 = rhs := by
    have hq2 := Int.emod_add_mul_ediv ((c0 : ℤ) - a0 - b0) 120
    have hq3 := Int.emod_add_mul_ediv ((b0 : ℤ) - a0) 120
    rw [hrel2] at hq2; rw [hrel3] at hq3
    dsimp only [rhs]; omega
  have hrhs_even : rhs % 2 = 0 := by omega
  have heps : ∃ eps ∈ ([0, 1] : List ℕ), b0 = (rhs / 2 + 60 * eps) % 120 := by
    by_cases hlt : b0 < 60
    · exact ⟨0, by simp, by omega⟩
    · exact ⟨1, by simp, by omega⟩
  obtain ⟨eps, heps_mem, hb0_eq⟩ := heps
  -- Check ok120 a0 b0 c0 = true from hI!
  have hok : ok120 a0 b0 c0 = true := by
    have hcheck : ∀ k : ℕ, Nat.Coprime k 120 →
        min ((k * a0) % 120) ((k * b0) % 120) < (k * c0) % 120 ∧
        (k * c0) % 120 < max ((k * a0) % 120) ((k * b0) % 120) := by
      intro k hk
      have h := hI.2.2.2.2 k hk
      have hmod_k : ∀ X : ℤ, ((k * mod120 X) % 120 : ℤ) = ((k : ℤ) * X) % 120 := by
        intro X
        have h1 : ((k * mod120 X) % 120 : ℤ) = ((k : ℤ) * (mod120 X : ℤ)) % 120 := by push_cast; rfl
        rw [h1, mod120_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have sA := hmod_k A; have sB := hmod_k B; have sC := hmod_k C
      dsimp only [a0, b0, c0]; omega
    have h1 := hcheck 1 (by decide)
    have h7 := hcheck 7 (by decide)
    have h11 := hcheck 11 (by decide)
    have h13 := hcheck 13 (by decide)
    simp only [ok120, List.all_cons, List.all_nil, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨ha0_pos.ne', hb0_pos.ne'⟩, hc0_pos.ne'⟩, ?_⟩
    exact ⟨⟨h1.1, h1.2⟩, ⟨h7.1, h7.2⟩, ⟨h11.1, h11.2⟩, ⟨h13.1, h13.2⟩, trivial⟩
  -- Apply finite_norm_classify!
  have hcl := finite_norm_classify d₁ hd1 d₂ hd2 d₃ hd3 h12 h23 eps heps_mem hrhs_even
    (by rwa [← hb0_eq, ← ha0_eq, ← hc0_eq])
  rcases hcl with ⟨hd2_60, hd3_60⟩ | hmem
  · -- Dihedral case: d₂ = 60 ∧ d₃ = 60 → 120 ∣ 2*(B - A) ∧ 120 ∣ 2*(A + B - C)!
    apply alg_dihedral_from_dvd hI
    right; right
    have h2BA : ((120 : ℕ) : ℤ) ∣ 2 * (B - A) := by
      simp only [Nat.cast_ofNat]
      have hm := mod120_eq (B - A); rw [hm3, hd3_60] at hm; norm_num at hm
      have hd := Int.emod_add_mul_ediv (B - A) 120
      refine ⟨1 + 2 * ((B - A) / 120), ?_⟩; linarith
    have h2ABC : ((120 : ℕ) : ℤ) ∣ 2 * (A + B - C) := by
      simp only [Nat.cast_ofNat]
      have hm := mod120_eq (C - A - B); rw [hm2, hd2_60] at hm; norm_num at hm
      have hd := Int.emod_add_mul_ediv (C - A - B) 120
      refine ⟨-(1 + 2 * ((C - A - B) / 120)), ?_⟩; linarith
    exact ⟨h2BA, h2ABC⟩
  · apply alg120_mod hI
    change Alg120 (a0 : ℤ) (b0 : ℤ) (c0 : ℤ)
    rw [hc0_eq, ha0_eq, hb0_eq]
    exact alg120_of_mem_platonic hmem

private lemma alg120_sorted {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C)
    (hd1 : dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd2 : dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd3 : dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (h12 : dist120 (-C) ≤ dist120 (C - A - B))
    (h23 : dist120 (C - A - B) ≤ dist120 (B - A)) :
    Alg120 A B C := by
  -- Step A: Normalize sign of (-C) via gauge_zero
  suffices hstep1 : ∀ A B C : ℤ, PCurvatureLinearODE.HypergeomInterlaces 120 A B C →
      dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (-C) ≤ dist120 (C - A - B) → dist120 (C - A - B) ≤ dist120 (B - A) →
      mod120 (-C) ≤ 60 → Alg120 A B C by
    by_cases hs1 : mod120 (-C) ≤ 60
    · exact hstep1 A B C hI hd1 hd2 hd3 h12 h23 hs1
    · apply alg120_gauge0
      obtain ⟨_, _, hC, _, _, _, _⟩ := interlacing_non_integrality hI
      have he1 : -(240 - C) = C - 120 - 120 := by ring
      have he2 : (240 - C) - (A + 120 - C) - (B + 120 - C) = C - A - B := by ring
      have he3 : (B + 120 - C) - (A + 120 - C) = B - A := by ring
      have hd1' : dist120 (-(240 - C)) = dist120 (-C) := by
        rw [he1, dist120_sub_120, dist120_sub_120, ← dist120_neg hC]
      have hm1' : mod120 (-(240 - C)) ≤ 60 := by
        have : mod120 (-(240 - C)) = mod120 C := by
          dsimp only [mod120]; rw [he1, Int.sub_emod_right, Int.sub_emod_right]
        rw [this]
        have hneg := mod120_neg hC
        have hlt := mod120_lt C
        omega
      exact hstep1 _ _ _ (interlace120_gauge0 hI) (hd1'.symm ▸ hd1)
        (by rw [he2]; exact hd2) (by rw [he3]; exact hd3)
        (by rw [hd1', he2]; exact h12) (by rw [he2, he3]; exact h23) hm1'
  intro A B C hI hd1 hd2 hd3 h12 h23 hs1
  -- Step B: Normalize sign of (C - A - B) via gauge_one
  suffices hstep2 : ∀ A B C : ℤ, PCurvatureLinearODE.HypergeomInterlaces 120 A B C →
      dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (-C) ≤ dist120 (C - A - B) → dist120 (C - A - B) ≤ dist120 (B - A) →
      mod120 (-C) ≤ 60 → mod120 (C - A - B) ≤ 60 → Alg120 A B C by
    by_cases hs2 : mod120 (C - A - B) ≤ 60
    · exact hstep2 A B C hI hd1 hd2 hd3 h12 h23 hs1 hs2
    · apply alg120_gauge1
      obtain ⟨_, _, _, _, _, hBA, hABC⟩ := interlacing_non_integrality hI
      simp only [Nat.cast_ofNat] at hBA hABC
      have hCAB : ¬ ((120 : ℤ) ∣ (C - A - B)) := fun ⟨q, hq⟩ => hABC ⟨-q, by linarith⟩
      have he2 : C - (C - A) - (C - B) = -(C - A - B) := by ring
      have he3 : (C - B) - (C - A) = -(B - A) := by ring
      have hd2' : dist120 (C - (C - A) - (C - B)) = dist120 (C - A - B) := by
        rw [he2, dist120_neg hCAB]
      have hd3' : dist120 ((C - B) - (C - A)) = dist120 (B - A) := by
        rw [he3, dist120_neg hBA]
      have hm2' : mod120 (C - (C - A) - (C - B)) ≤ 60 := by
        rw [he2, mod120_neg hCAB]; have := mod120_lt (C - A - B); omega
      exact hstep2 _ _ _ (interlace120_gauge1 hI) hd1 (hd2'.symm ▸ hd2) (hd3'.symm ▸ hd3)
        (hd2'.symm ▸ h12) (by rw [hd2', hd3']; exact h23) hs1 hm2'
  intro A B C hI hd1 hd2 hd3 h12 h23 hs1 hs2
  -- Step C: Normalize sign of (B - A) via symm_ab
  by_cases hs3 : mod120 (B - A) ≤ 60
  · exact alg120_normalized hI hd1 hd2 hd3 h12 h23 hs1 hs2 hs3
  · apply alg120_symm
    obtain ⟨_, _, _, _, _, hBA, _⟩ := interlacing_non_integrality hI
    have he2 : C - B - A = C - A - B := by ring
    have he3 : A - B = -(B - A) := by ring
    have hd3' : dist120 (A - B) = dist120 (B - A) := by rw [he3, dist120_neg hBA]
    have hm3' : mod120 (A - B) ≤ 60 := by
      rw [he3, mod120_neg hBA]; have := mod120_lt (B - A); omega
    exact alg120_normalized (interlace120_symm hI) hd1 (he2.symm ▸ hd2) (hd3'.symm ▸ hd3)
      (he2.symm ▸ h12) (by rw [he2, hd3']; exact h23) hs1 (he2.symm ▸ hs2) hm3'

private lemma alg120_platonic {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces 120 A B C)
    (hd1 : dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd2 : dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ))
    (hd3 : dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ)) :
    Alg120 A B C := by
  -- Helper swaps: swap12 via reflect_one_sub, swap13 via invert_x
  have swap12 : ∀ A B C : ℤ, PCurvatureLinearODE.HypergeomInterlaces 120 A B C →
      (let A' := A; let B' := B; let C' := A + B + 120 - C
       dist120 (-C') = dist120 (C - A - B) ∧
       dist120 (C' - A' - B') = dist120 (-C) ∧
       dist120 (B' - A') = dist120 (B - A)) := by
    intro A B C hI'
    refine ⟨?_, ?_, rfl⟩
    · have e : -(A + B + 120 - C) = (C - A - B) - 120 := by ring
      rw [e, dist120_sub_120]
    · have e : (A + B + 120 - C) - A - B = (-C) + 120 := by ring
      rw [e, dist120_add_120]
  have swap13 : ∀ A B C : ℤ, PCurvatureLinearODE.HypergeomInterlaces 120 A B C →
      (let A' := A; let B' := A + 120 - C; let C' := A + 120 - B
       dist120 (-C') = dist120 (B - A) ∧
       dist120 (C' - A' - B') = dist120 (C - A - B) ∧
       dist120 (B' - A') = dist120 (-C)) := by
    intro A B C hI'
    refine ⟨?_, ?_, ?_⟩
    · have e : -(A + 120 - B) = (B - A) - 120 := by ring
      rw [e, dist120_sub_120]
    · have e : (A + 120 - B) - A - (A + 120 - C) = C - A - B := by ring
      rw [e]
    · have e : (A + 120 - C) - A = (-C) + 120 := by ring
      rw [e, dist120_add_120]
  -- Reduce to d1 ≤ d2 ∧ d1 ≤ d3, then swap d2 ↔ d3 if needed
  suffices hmin1 : ∀ A B C : ℤ, PCurvatureLinearODE.HypergeomInterlaces 120 A B C →
      dist120 (-C) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (C - A - B) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (B - A) ∈ ([24, 30, 40, 48, 60] : List ℕ) →
      dist120 (-C) ≤ dist120 (C - A - B) → dist120 (-C) ≤ dist120 (B - A) →
      Alg120 A B C by
    by_cases h12 : dist120 (-C) ≤ dist120 (C - A - B)
    · by_cases h13 : dist120 (-C) ≤ dist120 (B - A)
      · exact hmin1 A B C hI hd1 hd2 hd3 h12 h13
      · apply alg120_invert
        have sw := swap13 A B C hI
        exact hmin1 _ _ _ (interlace120_invert hI) (sw.1.symm ▸ hd3) (sw.2.1.symm ▸ hd2)
          (sw.2.2.symm ▸ hd1) (by rw [sw.1, sw.2.1]; omega) (by rw [sw.1, sw.2.2]; omega)
    · by_cases h23 : dist120 (C - A - B) ≤ dist120 (B - A)
      · apply alg120_reflect
        have sw := swap12 A B C hI
        exact hmin1 _ _ _ (interlace120_reflect hI) (sw.1.symm ▸ hd2) (sw.2.1.symm ▸ hd1)
          (sw.2.2.symm ▸ hd3) (by rw [sw.1, sw.2.1]; omega) (by rw [sw.1, sw.2.2]; omega)
      · apply alg120_invert
        have sw := swap13 A B C hI
        exact hmin1 _ _ _ (interlace120_invert hI) (sw.1.symm ▸ hd3) (sw.2.1.symm ▸ hd2)
          (sw.2.2.symm ▸ hd1) (by rw [sw.1, sw.2.1]; omega) (by rw [sw.1, sw.2.2]; omega)
  intro A B C hI hd1 hd2 hd3 h12 h13
  by_cases h23 : dist120 (C - A - B) ≤ dist120 (B - A)
  · exact alg120_sorted hI hd1 hd2 hd3 h12 h23
  · -- Swap d2 ↔ d3 via reflect → invert → reflect!
    apply alg120_reflect
    have hI1 := interlace120_reflect hI
    have sw1 := swap12 A B C hI
    apply alg120_invert
    have hI2 := interlace120_invert hI1
    have sw2 := swap13 _ _ _ hI1
    apply alg120_reflect
    have hI3 := interlace120_reflect hI2
    have sw3 := swap12 _ _ _ hI2
    exact alg120_sorted hI3
      (by rw [sw3.1, sw2.2.1, sw1.2.1]; exact hd1)
      (by rw [sw3.2.1, sw2.1, sw1.2.2]; exact hd3)
      (by rw [sw3.2.2, sw2.2.2, sw1.1]; exact hd2)
      (by rw [sw3.1, sw2.2.1, sw1.2.1, sw3.2.1, sw2.1, sw1.2.2]; exact h13)
      (by rw [sw3.2.1, sw2.1, sw1.2.2, sw3.2.2, sw2.2.2, sw1.1]; omega)

/-! ### Step 4: Master Unconditional Interlacing Algebraicity Theorem -/

theorem allHypergeomAlg_of_interlacing {D : ℕ} {A B C : ℤ}
    (hI : PCurvatureLinearODE.HypergeomInterlaces D A B C) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDpos : 0 < D := by have := hI.1; omega
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  rcases interlacing_dichotomy hI with h1 | h2 | h3 | ⟨hmC, hmBA, hmABC⟩
  · exact alg_dihedral_from_dvd hI (Or.inl h1)
  · exact alg_dihedral_from_dvd hI (Or.inr (Or.inl h2))
  · exact alg_dihedral_from_dvd hI (Or.inr (Or.inr h3))
  · -- Platonic case: every exponent difference has order ≤ 5, so 120 * A, 120 * B, 120 * C are divisible by D!
    have hdvd60 : ∀ {X : ℤ}, (∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (D : ℤ) ∣ (m : ℤ) * X) →
        (D : ℤ) ∣ 60 * X := by
      rintro X ⟨m, hm1, hm5, ⟨q, hq⟩⟩
      have h60 : m ∣ 60 := by
        have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨r, hr⟩ := h60
      refine ⟨(r : ℤ) * q, ?_⟩
      have hrZ : (60 : ℤ) = (m : ℤ) * (r : ℤ) := by exact_mod_cast hr
      linear_combination (r : ℤ) * hq + X * hrZ
    obtain ⟨c60, hc60⟩ := hdvd60 hmC
    obtain ⟨u60, hu60⟩ := hdvd60 hmBA
    obtain ⟨v60, hv60⟩ := hdvd60 hmABC
    let A' : ℤ := v60 + c60 - u60
    let B' : ℤ := v60 + c60 + u60
    let C' : ℤ := 2 * c60
    have hA' : (D : ℤ) * A' = 120 * A := by dsimp only [A']; linarith
    have hB' : (D : ℤ) * B' = 120 * B := by dsimp only [B']; linarith
    have hC' : (D : ℤ) * C' = 120 * C := by dsimp only [C']; linarith
    have hI120 : PCurvatureLinearODE.HypergeomInterlaces 120 A' B' C' :=
      interlace_to_120 hI hA' hB' hC'
    obtain ⟨_, _, hC120, _, _, hBA120, hABC120⟩ := interlacing_non_integrality hI120
    have hlift_m : ∀ {X X' : ℤ}, (D : ℤ) * X' = 120 * X →
        (∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (D : ℤ) ∣ (m : ℤ) * X) →
        (∃ m : ℕ, 1 ≤ m ∧ m ≤ 5 ∧ (120 : ℤ) ∣ (m : ℤ) * X') := by
      rintro X X' hmul ⟨m, hm1, hm5, ⟨q, hq⟩⟩
      refine ⟨m, hm1, hm5, q, ?_⟩
      nlinarith
    have hd1 : dist120 (-C') ∈ ([24, 30, 40, 48, 60] : List ℕ) := by
      rw [dist120_neg hC120]
      exact dist120_mem_of_order_le5 hC120 (hlift_m hC' hmC)
    have hd2 : dist120 (C' - A' - B') ∈ ([24, 30, 40, 48, 60] : List ℕ) := by
      have hneg : C' - A' - B' = -(A' + B' - C') := by ring
      rw [hneg, dist120_neg hABC120]
      exact dist120_mem_of_order_le5 hABC120 (hlift_m (by linarith) hmABC)
    have hd3 : dist120 (B' - A') ∈ ([24, 30, 40, 48, 60] : List ℕ) :=
      dist120_mem_of_order_le5 hBA120 (hlift_m (by linarith) hmBA)
    have halg120 : Alg120 A' B' C' := alg120_platonic hI120 hd1 hd2 hd3
    have eA : (A : ℚ) / (D : ℚ) = (A' : ℚ) / 120 := by
      have hQ : (D : ℚ) * (A' : ℚ) = 120 * (A : ℚ) := by exact_mod_cast hA'
      field_simp [hDne]; linarith
    have eB : (B : ℚ) / (D : ℚ) = (B' : ℚ) / 120 := by
      have hQ : (D : ℚ) * (B' : ℚ) = 120 * (B : ℚ) := by exact_mod_cast hB'
      field_simp [hDne]; linarith
    have eC : (C : ℚ) / (D : ℚ) = (C' : ℚ) / 120 := by
      have hQ : (D : ℚ) * (C' : ℚ) = 120 * (C : ℚ) := by exact_mod_cast hC'
      field_simp [hDne]; linarith
    rw [eA, eB, eC]
    exact halg120

end D02Gauss
#print axioms D02Gauss.allHypergeomAlg_of_interlacing
