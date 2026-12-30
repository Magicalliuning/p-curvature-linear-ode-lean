/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.GaussInterlacing
public import PCurvatureLinearODE.ScalarTransfer
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
Unconditional converse for the Gauss hypergeometric equation modulo `p`:
if the integer-cleared Gauss ODE for `(D, A, B, C)` (`D > 0`) admits a full-rank
pair of polynomial solutions modulo `p` for all sufficiently large primes `p`,
then `AllHypergeomAlg (A/D) (B/D) (C/D)` holds unconditionally (either via the
interlacing theorem `allHypergeomAlg_of_interlacing` or via explicit two-solution
algebraic bases in the non-logarithmic reducible cases).
-/
noncomputable section
namespace D02Gauss
open Polynomial Matrix PCurvatureLinearODE

/-! ### Part 1: Mod-$p$ Recurrence Block Extraction and Inequality -/

private def modPBlock (p : ℕ) (f : (ZMod p)[X]) (m : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range p, C (f.coeff (m * p + i)) * X ^ i

private lemma coeff_modPBlock (p : ℕ) (f : (ZMod p)[X]) (m n : ℕ) :
    (modPBlock p f m).coeff n = if n < p then f.coeff (m * p + n) else 0 := by
  dsimp only [modPBlock]
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn.symm]
    · intro hn; exact (hn (Finset.mem_range.mpr h)).elim
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbp : b < p := Finset.mem_range.mp hb
    have hne : n ≠ b := by omega
    simp [hne]

private lemma sum_modPBlock_eq {p : ℕ} (hp : 0 < p) (f : (ZMod p)[X]) :
    ∑ m ∈ Finset.range (f.natDegree / p + 1), modPBlock p f m * X ^ (m * p) = f := by
  ext k
  rw [Polynomial.finset_sum_coeff]
  have hterm : ∀ m : ℕ, (modPBlock p f m * X ^ (m * p)).coeff k =
      if m = k / p then f.coeff k else 0 := by
    intro m
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle hmk hmk2
    · rw [coeff_modPBlock]
      have hrem : k - m * p = k % p := by
        subst hmk; have := Nat.div_add_mod' k p; omega
      rw [hrem, if_pos (Nat.mod_lt k hp), hmk]
      congr 1; exact (Nat.div_add_mod' k p)
    · rw [coeff_modPBlock]
      split_ifs with hlt
      · exfalso
        have h1 : k / p = m := by
          have : k = p * m + (k - m * p) := by rw [mul_comm]; omega
          rw [this, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
        exact hmk h1.symm
      · rfl
    · exfalso
      subst hmk2
      have := Nat.div_mul_le_self k p
      omega
    · rfl
  simp only [hterm]
  by_cases hk : k / p < f.natDegree / p + 1
  · rw [Finset.sum_eq_single (k / p)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have h1 : f.natDegree / p + 1 ≤ k / p := by omega
      have h2 : f.natDegree < (f.natDegree / p + 1) * p := by
        have := Nat.div_add_mod f.natDegree p
        have := Nat.mod_lt f.natDegree hp
        nlinarith
      have h3 : (f.natDegree / p + 1) * p ≤ (k / p) * p := Nat.mul_le_mul_right p h1
      have h4 : (k / p) * p ≤ k := Nat.div_mul_le_self k p
      omega
    · intro b hb
      have hlt : b < f.natDegree / p + 1 := Finset.mem_range.mp hb
      have hne : b ≠ k / p := by omega
      simp [hne]

private lemma derivative_mul_X_pow_mul_p {p : ℕ} (g : (ZMod p)[X]) (m : ℕ) :
    Polynomial.derivative (g * X ^ (m * p)) = Polynomial.derivative g * X ^ (m * p) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  have h0 : ((m * p : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [h0, map_zero, zero_mul, mul_zero, add_zero]

private lemma wronskian_zero_of_blocks_zero {p : ℕ} (hp : 0 < p) (y₀ y₁ : (ZMod p)[X])
    (hnone : ∀ m₀ m₁ : ℕ,
      modPBlock p y₀ m₀ * Polynomial.derivative (modPBlock p y₁ m₁) -
      modPBlock p y₁ m₁ * Polynomial.derivative (modPBlock p y₀ m₀) = 0) :
    y₀ * Polynomial.derivative y₁ - y₁ * Polynomial.derivative y₀ = 0 := by
  let d₀ := y₀.natDegree / p + 1
  let d₁ := y₁.natDegree / p + 1
  let f₀ (m : ℕ) := modPBlock p y₀ m
  let f₁ (m : ℕ) := modPBlock p y₁ m
  have hy₀ : y₀ = ∑ m ∈ Finset.range d₀, f₀ m * X ^ (m * p) := (sum_modPBlock_eq hp y₀).symm
  have hy₁ : y₁ = ∑ m ∈ Finset.range d₁, f₁ m * X ^ (m * p) := (sum_modPBlock_eq hp y₁).symm
  have hdy₀ : Polynomial.derivative y₀ =
      ∑ m ∈ Finset.range d₀, Polynomial.derivative (f₀ m) * X ^ (m * p) := by
    conv_lhs => rw [hy₀]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => derivative_mul_X_pow_mul_p _ m
  have hdy₁ : Polynomial.derivative y₁ =
      ∑ m ∈ Finset.range d₁, Polynomial.derivative (f₁ m) * X ^ (m * p) := by
    conv_lhs => rw [hy₁]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => derivative_mul_X_pow_mul_p _ m
  calc y₀ * Polynomial.derivative y₁ - y₁ * Polynomial.derivative y₀
      = (∑ m₀ ∈ Finset.range d₀, f₀ m₀ * X ^ (m₀ * p)) *
          (∑ m₁ ∈ Finset.range d₁, Polynomial.derivative (f₁ m₁) * X ^ (m₁ * p)) -
        (∑ m₁ ∈ Finset.range d₁, f₁ m₁ * X ^ (m₁ * p)) *
          (∑ m₀ ∈ Finset.range d₀, Polynomial.derivative (f₀ m₀) * X ^ (m₀ * p)) := by
          rw [← hy₀, ← hy₁, ← hdy₀, ← hdy₁]
    _ = (∑ m₀ ∈ Finset.range d₀, ∑ m₁ ∈ Finset.range d₁,
          f₀ m₀ * X ^ (m₀ * p) * (Polynomial.derivative (f₁ m₁) * X ^ (m₁ * p))) -
        (∑ m₁ ∈ Finset.range d₁, ∑ m₀ ∈ Finset.range d₀,
          f₁ m₁ * X ^ (m₁ * p) * (Polynomial.derivative (f₀ m₀) * X ^ (m₀ * p))) := by
          rw [Finset.sum_mul, Finset.sum_mul]; simp only [Finset.mul_sum]
    _ = (∑ m₀ ∈ Finset.range d₀, ∑ m₁ ∈ Finset.range d₁,
          f₀ m₀ * X ^ (m₀ * p) * (Polynomial.derivative (f₁ m₁) * X ^ (m₁ * p))) -
        (∑ m₀ ∈ Finset.range d₀, ∑ m₁ ∈ Finset.range d₁,
          f₁ m₁ * X ^ (m₁ * p) * (Polynomial.derivative (f₀ m₀) * X ^ (m₀ * p))) := by
          rw [Finset.sum_comm (s := Finset.range d₁)]
    _ = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun m₀ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun m₁ _ => ?_
          have h0 := hnone m₀ m₁
          calc f₀ m₀ * X ^ (m₀ * p) * (Polynomial.derivative (f₁ m₁) * X ^ (m₁ * p)) -
                f₁ m₁ * X ^ (m₁ * p) * (Polynomial.derivative (f₀ m₀) * X ^ (m₀ * p))
              = (f₀ m₀ * Polynomial.derivative (f₁ m₁) - f₁ m₁ * Polynomial.derivative (f₀ m₀)) *
                (X ^ (m₀ * p) * X ^ (m₁ * p)) := by ring
            _ = 0 := by rw [h0, zero_mul]

private lemma mod_p_ineq_of_two_sols {p : ℕ} [Fact p.Prime] {a b c : ZMod p}
    {y : Fin 2 → (ZMod p)[X]}
    (hW : (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0)
    (hsol : ∀ j : Fin 2,
      X * (1 - X) * Polynomial.derivative^[2] (y j) +
      (C c - C (a + b + 1) * X) * Polynomial.derivative (y j) +
      C (-a * b) * (y j) = 0) :
    (-c).val + 1 < p ∧ min (-a).val (-b).val ≤ (-c).val ∧ (-c).val < max (-a).val (-b).val := by
  have hp_prime : p.Prime := Fact.out
  have hp : 0 < p := hp_prime.pos
  let u : ℕ := (-a).val
  let v : ℕ := (-b).val
  let w : ℕ := (-c).val
  have hup : u < p := ZMod.val_lt _
  have hvp : v < p := ZMod.val_lt _
  have hwp : w < p := ZMod.val_lt _
  have ha_eq : a = -(u : ZMod p) := by
    dsimp only [u]; rw [ZMod.natCast_zmod_val, neg_neg]
  have hb_eq : b = -(v : ZMod p) := by
    dsimp only [v]; rw [ZMod.natCast_zmod_val, neg_neg]
  have hc_eq : c = -(w : ZMod p) := by
    dsimp only [w]; rw [ZMod.natCast_zmod_val, neg_neg]
  -- Extract a pair of block polynomials f, g with nonzero Wronskian
  have hW_ne : y 0 * Polynomial.derivative (y 1) - y 1 * Polynomial.derivative (y 0) ≠ 0 := by
    rw [Matrix.det_fin_two] at hW
    simpa [Function.iterate_zero, Function.iterate_one] using hW
  have hex_block : ∃ m₀ m₁ : ℕ,
      modPBlock p (y 0) m₀ * Polynomial.derivative (modPBlock p (y 1) m₁) -
      modPBlock p (y 1) m₁ * Polynomial.derivative (modPBlock p (y 0) m₀) ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    exact hW_ne (wronskian_zero_of_blocks_zero hp (y 0) (y 1) hnone)
  obtain ⟨m₀, m₁, hWfg⟩ := hex_block
  let f := modPBlock p (y 0) m₀
  let g := modPBlock p (y 1) m₁
  -- Linear independence of f and g over ZMod p
  have hlin : ∀ α β : ZMod p, C α * f + C β * g = 0 → α = 0 ∧ β = 0 := by
    intro α β hcomb
    by_cases hα : α = 0
    · subst hα
      simp only [map_zero, zero_mul, zero_add] at hcomb
      by_cases hβ : β = 0
      · exact ⟨rfl, hβ⟩
      · exfalso
        have hg0 : g = 0 := by
          have := congrArg (C β⁻¹ * ·) hcomb
          simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ] using this
        apply hWfg; simp [f, g, hg0]
    · exfalso
      have hf_eq : f = C (-(α⁻¹ * β)) * g := by
        have h1 := congrArg (C α⁻¹ * ·) hcomb
        simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul, mul_zero] at h1
        rw [map_neg, neg_mul]
        exact eq_neg_of_add_eq_zero_left h1
      have hW0 : f * Polynomial.derivative g - g * Polynomial.derivative f = 0 := by
        rw [hf_eq, Polynomial.derivative_C_mul]; ring
      exact hWfg hW0
  -- Recurrence predicate for degree < p solutions
  let IsRec (h : (ZMod p)[X]) : Prop :=
    (∀ k, p ≤ k → h.coeff k = 0) ∧
    (∀ n, n + 1 < p →
      ((n : ZMod p) + 1) * ((n : ZMod p) - (w : ZMod p)) * h.coeff (n + 1) =
      ((n : ZMod p) - (u : ZMod p)) * ((n : ZMod p) - (v : ZMod p)) * h.coeff n) ∧
    ((((p - 1 : ℕ) : ZMod p) - (u : ZMod p)) * (((p - 1 : ℕ) : ZMod p) - (v : ZMod p)) *
      h.coeff (p - 1) = 0)
  have hrec_block : ∀ (j : Fin 2) (m : ℕ), IsRec (modPBlock p (y j) m) := by
    intro j m
    refine ⟨fun k hk => by rw [coeff_modPBlock, if_neg (by omega)], fun n hn => ?_, ?_⟩
    · have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff (m * p + n)) (hsol j)
      rw [coeff_hypergeomOp, coeff_zero, sub_eq_zero] at h0
      have hcast : ((m * p + n : ℕ) : ZMod p) = (n : ZMod p) := by
        push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
      rw [hcast, ha_eq, hb_eq, hc_eq] at h0
      rw [coeff_modPBlock, if_pos hn, coeff_modPBlock, if_pos (by omega)]
      simpa only [sub_eq_add_neg, add_assoc] using h0
    · have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff (m * p + (p - 1))) (hsol j)
      rw [coeff_hypergeomOp, coeff_zero, sub_eq_zero] at h0
      have hcast : ((m * p + (p - 1) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
      have hp1 : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, ZMod.natCast_self]
      rw [hcast, hp1, zero_mul, zero_mul, ha_eq, hb_eq] at h0
      rw [coeff_modPBlock, if_pos (by omega)]
      simpa only [sub_eq_add_neg] using h0.symm
  have hrec_comb : ∀ {h₁ h₂ : (ZMod p)[X]}, IsRec h₁ → IsRec h₂ → ∀ α β : ZMod p,
      IsRec (C α * h₁ + C β * h₂) := by
    intro h₁ h₂ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ α β
    refine ⟨fun k hk => by simp [h1a k hk, h2a k hk], fun n hn => ?_, ?_⟩
    · simp only [coeff_add, coeff_C_mul]
      linear_combination α * h1b n hn + β * h2b n hn
    · simp only [coeff_add, coeff_C_mul]
      linear_combination α * h1c + β * h2c
  have hrec_f : IsRec f := hrec_block 0 m₀
  have hrec_g : IsRec g := hrec_block 1 m₁
  -- Helper: (n : ZMod p) - (m : ZMod p) ≠ 0 for distinct n, m < p
  have hne_zmod : ∀ n m : ℕ, n < p → m < p → n ≠ m → (n : ZMod p) - (m : ZMod p) ≠ 0 := by
    intro n m hnp hmp hnm he
    have hval := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt hnp, ZMod.val_natCast_of_lt hmp] at hval
    exact hnm hval
  have hsucc_ne : ∀ n : ℕ, n + 1 < p → ((n : ZMod p) + 1) ≠ 0 := by
    intro n hn he
    have h1 : ((n + 1 : ℕ) : ZMod p) = 0 := by simpa using he
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hn, ZMod.val_zero] at hv
    omega
  -- Uniqueness on [0..w]
  have huniq_lo : ∀ h : (ZMod p)[X], IsRec h → h.coeff 0 = 0 → ∀ n ≤ w, h.coeff n = 0 := by
    intro h ⟨_, hrec, _⟩ h0 n
    induction n with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hkw
      have heq := hrec k (by omega)
      rw [ih (by omega), mul_zero] at heq
      have hfac : ((k : ZMod p) + 1) * ((k : ZMod p) - (w : ZMod p)) ≠ 0 :=
        mul_ne_zero (hsucc_ne k (by omega)) (hne_zmod k w (by omega) hwp (by omega))
      exact (mul_eq_zero.mp heq).resolve_left hfac
  -- Uniqueness on [w+1..p-1]
  have huniq_hi : ∀ h : (ZMod p)[X], IsRec h → h.coeff (w + 1) = 0 →
      ∀ n, w + 1 ≤ n → n < p → h.coeff n = 0 := by
    intro h ⟨_, hrec, _⟩ hw1 n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hlo hhi
      by_cases hk : k = w
      · subst hk; exact hw1
      · have heq := hrec k hhi
        rw [ih (by omega) (by omega), mul_zero] at heq
        have hfac : ((k : ZMod p) + 1) * ((k : ZMod p) - (w : ZMod p)) ≠ 0 :=
          mul_ne_zero (hsucc_ne k hhi) (hne_zmod k w (by omega) hwp (by omega))
        exact (mul_eq_zero.mp heq).resolve_left hfac
  -- Step 1: Prove w + 1 < p!
  have hw_lt : w + 1 < p := by
    by_contra hge
    have hweq : w = p - 1 := by omega
    let h := C (g.coeff 0) * f + C (-(f.coeff 0)) * g
    have hh_rec : IsRec h := hrec_comb hrec_f hrec_g _ _
    have hh0 : h.coeff 0 = 0 := by simp [h]; ring
    have hh_zero : h = 0 := by
      ext k
      by_cases hkp : k < p
      · exact huniq_lo h hh_rec hh0 k (by omega)
      · exact hh_rec.1 k (by omega)
    obtain ⟨hg0, hf0_neg⟩ := hlin _ _ hh_zero
    have hf0 : f.coeff 0 = 0 := neg_eq_zero.mp hf0_neg
    have hf_zero : f = 0 := by
      ext k
      by_cases hkp : k < p
      · exact huniq_lo f hrec_f hf0 k (by omega)
      · exact hrec_f.1 k (by omega)
    exact hWfg (by simp [f, hf_zero])
  -- Helper: any h with IsRec h, h.coeff 0 = 0, h.coeff (w+1) = 0 is 0
  have hzero_of_two : ∀ h : (ZMod p)[X], IsRec h → h.coeff 0 = 0 → h.coeff (w + 1) = 0 → h = 0 := by
    intro h hh h0 hw1
    ext k
    by_cases hkp : k < p
    · by_cases hkw : k ≤ w
      · exact huniq_lo h hh h0 k hkw
      · exact huniq_hi h hh hw1 k (by omega) hkp
    · exact hh.1 k (by omega)
  -- Step 2: Prove min u v ≤ w!
  have hmin_le : min u v ≤ w := by
    have hex1 : ∃ h : (ZMod p)[X], IsRec h ∧ h.coeff 0 ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hf0 := hno f hrec_f
      have hg0 := hno g hrec_g
      let h := C (g.coeff (w + 1)) * f + C (-(f.coeff (w + 1))) * g
      have hh0 : h = 0 := hzero_of_two h (hrec_comb hrec_f hrec_g _ _)
        (by simp [h, hf0, hg0]) (by simp [h]; ring)
      obtain ⟨_, hf1_neg⟩ := hlin _ _ hh0
      have hf_zero : f = 0 := hzero_of_two f hrec_f hf0 (neg_eq_zero.mp hf1_neg)
      exact hWfg (by simp [f, hf_zero])
    obtain ⟨h₁, hh₁, h10⟩ := hex1
    by_contra hgt
    have hwu : w < u := by omega
    have hwv : w < v := by omega
    have hne_all : ∀ n ≤ w, h₁.coeff n ≠ 0 := by
      intro n
      induction n with
      | zero => intro _; exact h10
      | succ k ih =>
        intro hkw
        have heq := hh₁.2.1 k (by omega)
        intro hzero
        rw [hzero, mul_zero] at heq
        have hrhs : ((k : ZMod p) - (u : ZMod p)) * ((k : ZMod p) - (v : ZMod p)) * h₁.coeff k ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hne_zmod k u (by omega) hup (by omega))
            (hne_zmod k v (by omega) hvp (by omega))) (ih (by omega))
        exact hrhs heq.symm
    have heq_w := hh₁.2.1 w hw_lt
    simp only [sub_self, mul_zero, zero_mul] at heq_w
    have hrhs : ((w : ZMod p) - (u : ZMod p)) * ((w : ZMod p) - (v : ZMod p)) * h₁.coeff w ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hne_zmod w u hwp hup (by omega))
        (hne_zmod w v hwp hvp (by omega))) (hne_all w le_rfl)
    exact hrhs heq_w.symm
  -- Step 3: Prove w < max u v!
  have hlt_max : w < max u v := by
    have hex2 : ∃ h : (ZMod p)[X], IsRec h ∧ h.coeff (w + 1) ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hf1 := hno f hrec_f
      have hg1 := hno g hrec_g
      let h := C (g.coeff 0) * f + C (-(f.coeff 0)) * g
      have hh0 : h = 0 := hzero_of_two h (hrec_comb hrec_f hrec_g _ _)
        (by simp [h]; ring) (by simp [h, hf1, hg1])
      obtain ⟨_, hf0_neg⟩ := hlin _ _ hh0
      have hf_zero : f = 0 := hzero_of_two f hrec_f (neg_eq_zero.mp hf0_neg) hf1
      exact hWfg (by simp [f, hf_zero])
    obtain ⟨h₂, hh₂, h21⟩ := hex2
    by_contra hle
    have huw : u ≤ w := by omega
    have hvw : v ≤ w := by omega
    have hne_all : ∀ n, w + 1 ≤ n → n < p → h₂.coeff n ≠ 0 := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro hlo hhi
        by_cases hk : k = w
        · subst hk; exact h21
        · have heq := hh₂.2.1 k hhi
          intro hzero
          rw [hzero, mul_zero] at heq
          have hrhs : ((k : ZMod p) - (u : ZMod p)) * ((k : ZMod p) - (v : ZMod p)) * h₂.coeff k ≠ 0 :=
            mul_ne_zero (mul_ne_zero (hne_zmod k u (by omega) hup (by omega))
              (hne_zmod k v (by omega) hvp (by omega))) (ih (by omega) (by omega))
          exact hrhs heq.symm
    have heq_end := hh₂.2.2
    have hrhs : (((p - 1 : ℕ) : ZMod p) - (u : ZMod p)) * (((p - 1 : ℕ) : ZMod p) - (v : ZMod p)) *
        h₂.coeff (p - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hne_zmod (p - 1) u (by omega) hup (by omega))
        (hne_zmod (p - 1) v (by omega) hvp (by omega))) (hne_all (p - 1) (by omega) (by omega))
    exact hrhs heq_end
  exact ⟨hw_lt, hmin_le, hlt_max⟩

/-! ### Part 2: Explicit Algebraic Two-Solution Bases for Reducible Base Cases -/

private lemma allHypergeomAlg_of_two_sols {a b c : ℚ}
    (htwo : ∀ (F R : Type) [Field F] [CharZero F] [IsAlgClosed F]
      [CommRing R] [IsDomain R] [Algebra R F] [FaithfulSMul R F]
      (D : Derivation ℤ F F) (x : F), IsAlgebraic R x → D x = 1 →
      ∃ y₁ y₂ : F, IsAlgebraic R y₁ ∧ IsAlgebraic R y₂ ∧
        HypergeomEq D a b c x y₁ ∧ HypergeomEq D a b c x y₂ ∧
        y₁ * D y₂ - D y₁ * y₂ ≠ 0) :
    AllHypergeomAlg a b c := by
  intro F R _ _ _ _ _ _ _ D hc _ x y hxa hx hy
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  have hx01 : x * (1 - x) ≠ 0 := mul_ne_zero hx0 hx1
  obtain ⟨y₁, y₂, h1a, h2a, h1e, h2e, hW0⟩ := htwo F R D x hxa hx
  let W : F := y₁ * D y₂ - D y₁ * y₂
  have hwronsk_ode : ∀ u v : F, HypergeomEq D a b c x u → HypergeomEq D a b c x v →
      x * (1 - x) * D (u * D v - D u * v) = -(((c : F) - ((a + b + 1 : ℚ) : F) * x) * (u * D v - D u * v)) := by
    intro u v hu hv
    unfold HypergeomEq at hu hv
    have hDuv : D (u * D v - D u * v) = u * D (D v) - D (D u) * v := by
      simp only [map_sub, Derivation.leibniz, smul_eq_mul]; ring
    rw [hDuv]
    linear_combination u * hv - v * hu
  have hconst_ratio : ∀ u v : F, HypergeomEq D a b c x u → HypergeomEq D a b c x v →
      D ((u * D v - D u * v) / W) = 0 := by
    intro u v hu hv
    rw [D_div D hW0]
    have hnum : W * D (u * D v - D u * v) - (u * D v - D u * v) * D W = 0 := by
      apply mul_left_cancel₀ hx01
      rw [mul_zero]
      have h1 := hwronsk_ode u v hu hv
      have h2 := hwronsk_ode y₁ y₂ h1e h2e
      linear_combination W * h1 - (u * D v - D u * v) * h2
    rw [hnum, zero_div]
  let c₁ : F := (y * D y₂ - D y * y₂) / W
  let c₂ : F := (y₁ * D y - D y₁ * y) / W
  have hc₁ : IsAlgebraic R c₁ := hc c₁ (hconst_ratio y y₂ hy h2e)
  have hc₂ : IsAlgebraic R c₂ := hc c₂ (hconst_ratio y₁ y h1e hy)
  have hy_eq : y = c₁ * y₁ + c₂ * y₂ := by
    have hW0' : W ≠ 0 := hW0
    apply mul_left_cancel₀ hW0'
    dsimp only [c₁, c₂]
    field_simp [hW0']
    dsimp only [W]
    ring
  rw [hy_eq]
  exact (hc₁.mul h1a).add (hc₂.mul h2a)

private def hcoeff (a b c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((n : ℚ) + a) * ((n : ℚ) + b) / (((n : ℚ) + 1) * ((n : ℚ) + c)) * hcoeff a b c n

private def hpoly (a b c : ℚ) (N : ℕ) : ℚ[X] :=
  ∑ n ∈ Finset.range (N + 1), C (hcoeff a b c n) * X ^ n

private lemma coeff_hpoly (a b c : ℚ) (N n : ℕ) :
    (hpoly a b c N).coeff n = if n ≤ N then hcoeff a b c n else 0 := by
  dsimp only [hpoly]
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hne : n ≠ k := by omega
    simp [hne]

private lemma eval_zero_hpoly (a b c : ℚ) (N : ℕ) : (hpoly a b c N).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hpoly, if_pos (Nat.zero_le N)]
  rfl

private lemma hpoly_solves_poly {a b c : ℚ} {N : ℕ}
    (ha : a = -(N : ℚ)) (hc : ∀ k < N, (k : ℚ) + c ≠ 0) :
    X * (1 - X) * (hpoly a b c N).derivative.derivative +
      (C c - C (a + b + 1) * X) * (hpoly a b c N).derivative +
      C (-a * b) * hpoly a b c N = 0 := by
  ext n
  have hco := coeff_hypergeomOp a b c (hpoly a b c N) n
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hco
  rw [hco, coeff_zero, sub_eq_zero, coeff_hpoly, coeff_hpoly]
  by_cases hn : n < N
  · rw [if_pos (by omega), if_pos (by omega)]
    dsimp only [hcoeff]
    have h1 : ((n : ℚ) + 1) * ((n : ℚ) + c) ≠ 0 :=
      mul_ne_zero (by positivity) (hc n hn)
    rw [← mul_assoc, mul_div_cancel₀ _ h1]
  · by_cases heq : n = N
    · subst heq
      rw [if_neg (by omega), if_pos le_rfl, ha]
      ring
    · rw [if_neg (by omega), if_neg (by omega)]
      ring

private lemma aeval_hpoly_solves {F : Type} [Field F] [CharZero F]
    (D : Derivation ℤ F F) {x : F} (hx : D x = 1)
    {a b c : ℚ} {N : ℕ} (ha : a = -(N : ℚ)) (hc : ∀ k < N, (k : ℚ) + c ≠ 0) :
    HypergeomEq D a b c x (aeval x (hpoly a b c N)) := by
  have hp := congrArg (aeval x) (hpoly_solves_poly (b := b) ha hc)
  have hD1 : D (aeval x (hpoly a b c N)) = aeval x (hpoly a b c N).derivative := by
    rw [D_aeval_rat D, hx, mul_one]
  have hD2 : D (D (aeval x (hpoly a b c N))) = aeval x (hpoly a b c N).derivative.derivative := by
    rw [hD1, D_aeval_rat D, hx, mul_one]
  unfold HypergeomEq
  rw [hD2, hD1]
  simp only [map_add, map_sub, map_mul, map_one, map_zero, aeval_X, aeval_C,
    eq_ratCast] at hp
  push_cast at hp ⊢
  linear_combination hp

private lemma aeval_rat_alg {F R : Type} [Field F] [CharZero F]
    [CommRing R] [IsDomain R] [Algebra R F] {x : F} (hxa : IsAlgebraic R x) (p : ℚ[X]) :
    IsAlgebraic R (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n q =>
    rw [aeval_monomial, eq_ratCast]
    exact (alg_rat q).mul (hxa.pow n)

/-- Reducible Base Case R1: `a = -N ≤ 0`, `c - b = M + 1 ≥ 1`, no denominator zeros, `c ≠ 1`. -/
private lemma alg_reducible_R1 {a b c : ℚ} {N M : ℕ}
    (ha : a = -(N : ℚ)) (hcb : c - b = (M : ℚ) + 1)
    (hc1 : ∀ k < N, (k : ℚ) + c ≠ 0) (hc2 : ∀ k < M, (k : ℚ) + (2 - c) ≠ 0) (hc_ne1 : c ≠ 1) :
    AllHypergeomAlg a b c := by
  apply allHypergeomAlg_of_two_sols
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  let P₁ := hpoly a b c N
  let P₂ := hpoly (b + 1 - c) (a + 1 - c) (2 - c) M
  have hb2 : b + 1 - c = -(M : ℚ) := by linarith
  obtain ⟨w, hw0, hwa, hdw⟩ := exists_rat_pow_factor (R := R) D hx0 hxa (1 - c)
  rw [hx, mul_one] at hdw
  let y₁ : F := aeval x P₁
  let u₂ : F := aeval x P₂
  let y₂ : F := w * u₂
  have hy₁_sol : HypergeomEq D a b c x y₁ := aeval_hpoly_solves D hx ha hc1
  have hu₂_sol : HypergeomEq D (a + 1 - c) (b + 1 - c) (2 - c) x u₂ := by
    have h := aeval_hpoly_solves D hx hb2 hc2 (b := a + 1 - c)
    unfold HypergeomEq at h ⊢
    push_cast at h ⊢
    linear_combination h
  have hDw : D w = ((1 - c : ℚ) : F) / x * w := by
    rw [div_mul_eq_mul_div, eq_div_iff hx0]; linear_combination hdw
  have hy₂_sol : HypergeomEq D a b c x y₂ := by
    have hDy₂ : D y₂ = w * (D u₂ + ((1 - c : ℚ) : F) / x * u₂) := by
      dsimp only [y₂]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw]; ring
    have hDDy₂ : D (D y₂) = w * (D (D u₂) + 2 * ((1 - c : ℚ) : F) / x * D u₂ +
        ((1 - c : ℚ) : F) * (((1 - c : ℚ) : F) - 1) / x ^ 2 * u₂) := by
      rw [hDy₂, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw, map_add,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_div D hx0, D_rat D, hx]
      field_simp [hx0]; ring
    unfold HypergeomEq at hu₂_sol ⊢
    rw [hDDy₂, hDy₂]
    dsimp only [y₂]
    push_cast at hu₂_sol ⊢
    apply mul_left_cancel₀ (inv_ne_zero hw0)
    rw [mul_zero]
    field_simp [hx0, hw0]
    linear_combination x * hu₂_sol
  have hW_ne : y₁ * D y₂ - D y₁ * y₂ ≠ 0 := by
    let Q : ℚ[X] := C (1 - c) * P₁ * P₂ + X * (P₁ * P₂.derivative - P₁.derivative * P₂)
    have hQ0 : Q.eval 0 ≠ 0 := by
      simp [Q, P₁, P₂, eval_zero_hpoly, sub_eq_zero, hc_ne1.symm]
    have hQx : aeval x Q ≠ 0 := aeval_rat_ne_zero D hx Q (fun e => hQ0 (by rw [e, eval_zero]))
    have hrel : x * (y₁ * D y₂ - D y₁ * y₂) = w * aeval x Q := by
      have hDy₁ : D y₁ = aeval x P₁.derivative := by rw [D_aeval_rat D, hx, mul_one]
      have hDu₂ : D u₂ = aeval x P₂.derivative := by rw [D_aeval_rat D, hx, mul_one]
      have hDy₂ : D y₂ = w * (D u₂ + ((1 - c : ℚ) : F) / x * u₂) := by
        dsimp only [y₂]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw]; ring
      rw [hDy₂, hDy₁, hDu₂]
      dsimp only [Q, y₁, u₂, y₂]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, eq_ratCast]
      push_cast
      field_simp [hx0]
      ring
    intro h0
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero hw0 hQx hrel.symm
  exact ⟨y₁, y₂, aeval_rat_alg hxa P₁, hwa.mul (aeval_rat_alg hxa P₂), hy₁_sol, hy₂_sol, hW_ne⟩

/-- Reducible Base Case R2: `a = -N ≤ 0`, `b = M + 1 ≥ 1`, no denominator zeros, `c ≠ 1`. -/
private lemma alg_reducible_R2 {a b c : ℚ} {N M : ℕ}
    (ha : a = -(N : ℚ)) (hb : b = (M : ℚ) + 1)
    (hc1 : ∀ k < N, (k : ℚ) + c ≠ 0) (hc2 : ∀ k < M, (k : ℚ) + (2 - c) ≠ 0) (hc_ne1 : c ≠ 1) :
    AllHypergeomAlg a b c := by
  apply allHypergeomAlg_of_two_sols
  intro F R _ _ _ _ _ _ _ D x hxa hx
  have hx0 : x ≠ 0 := x_ne_zero D hx
  have hx1 : 1 - x ≠ 0 := one_sub_x_ne_zero D hx
  let P₁ := hpoly a b c N
  let P₂ := hpoly (1 - b) (1 - a) (2 - c) M
  have hb2 : 1 - b = -(M : ℚ) := by linarith
  obtain ⟨w₁, hw10, hw1a, hdw1⟩ := exists_rat_pow_factor (R := R) D hx0 hxa (1 - c)
  obtain ⟨w₂, hw20, hw2a, hdw2⟩ := exists_rat_pow_factor (R := R) D hx1 (isAlgebraic_one.sub hxa) (c - a - b)
  rw [hx, mul_one] at hdw1
  have hD1x : D (1 - x) = -1 := by rw [map_sub, Derivation.map_one_eq_zero, hx, zero_sub]
  rw [hD1x] at hdw2
  let y₁ : F := aeval x P₁
  let u₂ : F := aeval x P₂
  let y₂ : F := w₁ * w₂ * u₂
  have hy₁_sol : HypergeomEq D a b c x y₁ := aeval_hpoly_solves D hx ha hc1
  have hu₂_sol : HypergeomEq D (1 - a) (1 - b) (2 - c) x u₂ := by
    have h := aeval_hpoly_solves D hx hb2 hc2 (b := 1 - a)
    unfold HypergeomEq at h ⊢
    push_cast at h ⊢
    linear_combination h
  have hDw1 : D w₁ = ((1 - c : ℚ) : F) / x * w₁ := by
    rw [div_mul_eq_mul_div, eq_div_iff hx0]; linear_combination hdw1
  have hDw2 : D w₂ = -(((c - a - b : ℚ) : F) / (1 - x)) * w₂ := by
    apply mul_left_cancel₀ hx1
    field_simp [hx1]
    linear_combination hdw2
  let g : F := ((1 - c : ℚ) : F) / x - ((c - a - b : ℚ) : F) / (1 - x)
  have hDw12 : D (w₁ * w₂) = g * (w₁ * w₂) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw1, hDw2]; dsimp only [g]; ring
  have hDg : D g = -((1 - c : ℚ) : F) / x ^ 2 - ((c - a - b : ℚ) : F) / (1 - x) ^ 2 := by
    dsimp only [g]
    rw [map_sub, D_div D hx0, D_div D hx1, D_rat D, D_rat D, hx, hD1x]
    field_simp [hx0, hx1]; ring
  have hy₂_sol : HypergeomEq D a b c x y₂ := by
    have hDy₂ : D y₂ = w₁ * w₂ * (D u₂ + g * u₂) := by
      dsimp only [y₂]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw12]; ring
    have hDDy₂ : D (D y₂) = w₁ * w₂ * (D (D u₂) + 2 * g * D u₂ + (D g + g ^ 2) * u₂) := by
      rw [hDy₂, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw12, map_add,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    unfold HypergeomEq at hu₂_sol ⊢
    rw [hDDy₂, hDy₂, hDg]
    dsimp only [y₂, g]
    push_cast at hu₂_sol ⊢
    have hw12 : w₁ * w₂ ≠ 0 := mul_ne_zero hw10 hw20
    apply mul_left_cancel₀ (inv_ne_zero hw12)
    rw [mul_zero]
    field_simp [hx0, hx1, hw10, hw20]
    linear_combination x * (1 - x) * hu₂_sol
  have hW_ne : y₁ * D y₂ - D y₁ * y₂ ≠ 0 := by
    let Q : ℚ[X] := (C (1 - c) * (1 - X) - C (c - a - b) * X) * P₁ * P₂ +
      X * (1 - X) * (P₁ * P₂.derivative - P₁.derivative * P₂)
    have hQ0 : Q.eval 0 ≠ 0 := by
      simp [Q, P₁, P₂, eval_zero_hpoly, sub_eq_zero, hc_ne1.symm]
    have hQx : aeval x Q ≠ 0 := aeval_rat_ne_zero D hx Q (fun e => hQ0 (by rw [e, eval_zero]))
    have hrel : x * (1 - x) * (y₁ * D y₂ - D y₁ * y₂) = w₁ * w₂ * aeval x Q := by
      have hDy₁ : D y₁ = aeval x P₁.derivative := by rw [D_aeval_rat D, hx, mul_one]
      have hDu₂ : D u₂ = aeval x P₂.derivative := by rw [D_aeval_rat D, hx, mul_one]
      have hDy₂ : D y₂ = w₁ * w₂ * (D u₂ + g * u₂) := by
        dsimp only [y₂]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDw12]; ring
      rw [hDy₂, hDy₁, hDu₂]
      dsimp only [Q, y₁, u₂, y₂, g]
      simp only [map_add, map_sub, map_mul, map_one, aeval_X, aeval_C, eq_ratCast]
      push_cast
      field_simp [hx0, hx1]
      ring
    intro h0
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero (mul_ne_zero hw10 hw20) hQx hrel.symm
  exact ⟨y₁, y₂, aeval_rat_alg hxa P₁, (hw1a.mul hw2a).mul (aeval_rat_alg hxa P₂), hy₁_sol, hy₂_sol, hW_ne⟩

/-! ### Part 3: Dirichlet Arithmetic Classification and Master Converse Theorem -/

private lemma rat_not_int_of_not_dvd {D : ℕ} (hD : 0 < D) {X : ℤ} (hnd : ¬ ((D : ℤ) ∣ X)) :
    ∀ k : ℤ, (X : ℚ) / (D : ℚ) ≠ k := by
  intro k he
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hm : (X : ℚ) = (D : ℚ) * (k : ℚ) := by rw [div_eq_iff hDne] at he; linarith
  have hint : X = (D : ℤ) * k := by exact_mod_cast hm
  exact hnd ⟨k, hint⟩

private lemma zmod_neg_div_val_of_dvd {D p : ℕ} [Fact p.Prime] (hDp : ¬ p ∣ D)
    {X m : ℤ} (hm : X = (D : ℤ) * m) (hmp : m.natAbs + 1 < p) :
    let u := (-((X : ZMod p) / (D : ZMod p))).val
    (m ≤ 0 → u = (-m).toNat) ∧ (1 ≤ m → u = p - m.toNat) := by
  have hD0 : (D : ZMod p) ≠ 0 := fun h => hDp ((ZMod.natCast_eq_zero_iff D p).mp h)
  have hdiv : (X : ZMod p) / (D : ZMod p) = (m : ZMod p) := by
    rw [hm, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hD0]
  dsimp only
  rw [hdiv]
  constructor
  · intro hle
    have hneg : -(m : ZMod p) = (((-m).toNat : ℕ) : ZMod p) := by
      have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, this, Int.cast_neg]
    rw [hneg, ZMod.val_natCast_of_lt (by omega)]
  · intro hge
    have hneg : -(m : ZMod p) = (((p - m.toNat : ℕ) : ℕ) : ZMod p) := by
      have h1 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have h2 : (p - m.toNat : ℕ) + m.toNat = p := Nat.sub_add_cancel (by omega)
      have h3 : ((p - m.toNat : ℕ) : ZMod p) + (m.toNat : ZMod p) = 0 := by
        rw [← Nat.cast_add, h2, ZMod.natCast_self]
      have h4 : (m : ZMod p) = (m.toNat : ZMod p) := by rw [← Int.cast_natCast, h1]
      rw [h4]; exact (eq_neg_of_add_eq_zero_left h3).symm
    rw [hneg, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_neg_div_val_of_not_dvd {D p k : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : ¬ p ∣ D)
    (hk : (k : ZMod D) * (p : ZMod D) = 1) {X : ℤ} (hnd : ¬ ((D : ℤ) ∣ X)) (hXp : X.natAbs < p) :
    (D : ℤ) * ((-((X : ZMod p) / (D : ZMod p))).val : ℤ) = ((k : ℤ) * X % (D : ℤ)) * p - X := by
  obtain ⟨n, hnp, hdn, hmod⟩ := Residues.lift hD hk X hnd hXp
  have hD0 : (D : ZMod p) ≠ 0 := fun h => hDp ((ZMod.natCast_eq_zero_iff D p).mp h)
  have heq : -((X : ZMod p) / (D : ZMod p)) = (n : ZMod p) := by
    apply mul_left_cancel₀ hD0
    rw [mul_neg, mul_div_cancel₀ _ hD0]
    exact (eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hmod)).symm
  rw [heq, ZMod.val_natCast_of_lt hnp]
  exact hdn

private def ModPIneq (D p₀ : ℕ) (A B C : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], max p₀ (D + 1) ≤ p →
    let u := (-((A : ZMod p) / (D : ZMod p))).val
    let v := (-((B : ZMod p) / (D : ZMod p))).val
    let w := (-((C : ZMod p) / (D : ZMod p))).val
    w + 1 < p ∧ min u v ≤ w ∧ w < max u v

private lemma mod_p_ineq_from_hmod {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hp₀ : ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0) :
    ModPIneq D p₀ A B C := by
  intro p _ hge
  have hp : p.Prime := Fact.out
  obtain ⟨y, hw_or, hsol⟩ := hp₀ p (le_trans (le_max_left _ _) hge) hp
  have hW : (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0 :=
    hw_or.elim (Transfer.wronskian_ne_zero hp.pos) id
  have hD0 : (D : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hD (lt_of_lt_of_le (Nat.lt_succ_self D) (le_trans (le_max_right _ _) hge))
      ((ZMod.natCast_eq_zero_iff D p).mp h)
  have hD2 : ((D : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hD0
  have hsol' : ∀ j : Fin 2,
      X * (1 - X) * Polynomial.derivative^[2] (y j) +
      (Polynomial.C ((C : ZMod p) / (D : ZMod p)) -
        Polynomial.C ((A : ZMod p) / (D : ZMod p) + (B : ZMod p) / (D : ZMod p) + 1) * X) *
        Polynomial.derivative (y j) +
      Polynomial.C (-((A : ZMod p) / (D : ZMod p)) * ((B : ZMod p) / (D : ZMod p))) * (y j) = 0 := by
    intro j
    have hj := hsol j
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hj
    simp only [hypergeomCoeff, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_natCast, Int.coe_castRingHom, Int.cast_neg,
      Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Function.iterate_zero,
      Function.iterate_one, id_eq] at hj
    have hscale : Polynomial.C ((D : ZMod p) ^ 2) *
        (X * (1 - X) * Polynomial.derivative^[2] (y j) +
        (Polynomial.C ((C : ZMod p) / (D : ZMod p)) -
          Polynomial.C ((A : ZMod p) / (D : ZMod p) + (B : ZMod p) / (D : ZMod p) + 1) * X) *
          Polynomial.derivative (y j) +
        Polynomial.C (-((A : ZMod p) / (D : ZMod p)) * ((B : ZMod p) / (D : ZMod p))) * (y j)) = 0 := by
      rw [← hj]
      have h1 : (D : ZMod p) ^ 2 * ((C : ZMod p) / (D : ZMod p)) = (D : ZMod p) * (C : ZMod p) := by
        rw [sq, mul_assoc, mul_div_cancel₀ _ hD0]
      have h2 : (D : ZMod p) ^ 2 * ((A : ZMod p) / (D : ZMod p) + (B : ZMod p) / (D : ZMod p) + 1) =
          (D : ZMod p) * ((A : ZMod p) + (B : ZMod p) + (D : ZMod p)) := by
        rw [mul_add, mul_add, sq, mul_assoc, mul_div_cancel₀ _ hD0, mul_assoc,
          mul_div_cancel₀ _ hD0]; ring
      have h3 : (D : ZMod p) ^ 2 * (-((A : ZMod p) / (D : ZMod p)) * ((B : ZMod p) / (D : ZMod p))) =
          -(A : ZMod p) * (B : ZMod p) := by
        calc (D : ZMod p) ^ 2 * (-((A : ZMod p) / (D : ZMod p)) * ((B : ZMod p) / (D : ZMod p)))
            = -(((D : ZMod p) * ((A : ZMod p) / (D : ZMod p))) *
                ((D : ZMod p) * ((B : ZMod p) / (D : ZMod p)))) := by ring
          _ = -((A : ZMod p) * (B : ZMod p)) := by rw [mul_div_cancel₀ _ hD0, mul_div_cancel₀ _ hD0]
          _ = -(A : ZMod p) * (B : ZMod p) := by ring
      have e1 : Polynomial.C ((D : ZMod p) ^ 2) * Polynomial.C ((C : ZMod p) / (D : ZMod p)) =
          Polynomial.C ((D : ZMod p) * (C : ZMod p)) := by
        rw [← map_mul, h1]
      have e2 : Polynomial.C ((D : ZMod p) ^ 2) *
          Polynomial.C ((A : ZMod p) / (D : ZMod p) + (B : ZMod p) / (D : ZMod p) + 1) =
          Polynomial.C ((D : ZMod p) * ((A : ZMod p) + (B : ZMod p) + (D : ZMod p))) := by
        rw [← map_mul, h2]
      have e3 : Polynomial.C ((D : ZMod p) ^ 2) *
          Polynomial.C (-((A : ZMod p) / (D : ZMod p)) * ((B : ZMod p) / (D : ZMod p))) =
          Polynomial.C (-(A : ZMod p) * (B : ZMod p)) := by
        rw [← map_mul, h3]
      simp only [map_mul, map_add, map_neg, map_pow, map_natCast] at e1 e2 e3 ⊢
      linear_combination e1 * Polynomial.derivative (y j) - e2 * X * Polynomial.derivative (y j) + e3 * y j
    exact (mul_eq_zero.mp hscale).resolve_left (mt Polynomial.C_eq_zero.mp hD2)
  exact mod_p_ineq_of_two_sols hW hsol'

private lemma dirichlet_prime_inv {D p₀ : ℕ} (hD : 0 < D) (k N : ℕ) (hk : k.Coprime D) :
    ∃ p : ℕ, max (max p₀ (D + 1)) N < p ∧ p.Prime ∧ (k : ZMod D) * (p : ZMod D) = 1 := by
  obtain ⟨ki, hki_cop, hki_mul⟩ := Residues.inverse hk
  obtain ⟨p, hpgt, hp_prime, hmodEq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (max p₀ (D + 1)) N) hD.ne' hki_cop
  refine ⟨p, hpgt, hp_prime, ?_⟩
  have hpz : (p : ZMod D) = (ki : ZMod D) := (ZMod.natCast_eq_natCast_iff p ki D).mpr hmodEq
  rw [hpz, mul_comm]; exact hki_mul

private lemma both_le_dvd {D : ℕ} (hD : 0 < D) {X Y : ℤ}
    (hX : ¬ ((D : ℤ) ∣ X)) (hY : ¬ ((D : ℤ) ∣ Y))
    (hle : ∀ k : ℕ, k.Coprime D → (k * X) % (D : ℤ) ≤ (k * Y) % (D : ℤ)) :
    (D : ℤ) ∣ (Y - X) := by
  have hD2 : 2 ≤ D := by
    by_contra hlt; have hD1 : D = 1 := by omega
    subst hD1; exact hX (one_dvd X)
  have h1 := hle 1 (Nat.coprime_one_left D)
  have hcopDm1 : (D - 1).Coprime D := by
    rw [Nat.coprime_comm]
    have : D = (D - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hDm1 := hle (D - 1) hcopDm1
  have hflip : ∀ Z : ℤ, ¬ ((D : ℤ) ∣ Z) →
      (((D - 1 : ℕ) : ℤ) * Z) % (D : ℤ) = (D : ℤ) - Z % (D : ℤ) := by
    intro Z hZ
    have hdiv := Int.emod_add_mul_ediv Z (D : ℤ)
    have hZ0 : 0 < Z % (D : ℤ) :=
      lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (fun e => hZ (Int.dvd_of_emod_eq_zero e.symm))
    have hZ1 : Z % (D : ℤ) < D := Int.emod_lt_of_pos _ (by omega)
    have hD1Z : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
    rw [hD1Z]
    have hs : ((D : ℤ) - 1) * Z = ((D : ℤ) - Z % D) + (D : ℤ) * (Z - 1 - Z / D) := by linarith
    rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hflip X hX, hflip Y hY] at hDm1
  simp only [Nat.cast_one, one_mul] at h1
  have heq_mod : X % (D : ℤ) = Y % (D : ℤ) := by omega
  have hdivX := Int.emod_add_mul_ediv X (D : ℤ)
  have hdivY := Int.emod_add_mul_ediv Y (D : ℤ)
  exact ⟨Y / D - X / D, by linarith⟩

private lemma mod_le_of_val_le {D : ℕ} (hD : 0 < D) {X Y : ℤ} {k p : ℕ} [Fact p.Prime]
    (hpN : X.natAbs + Y.natAbs + 1 < p) (hDp : ¬ p ∣ D) (hk : (k : ZMod D) * (p : ZMod D) = 1)
    (hX : ¬ ((D : ℤ) ∣ X)) (hY : ¬ ((D : ℤ) ∣ Y))
    (hle : (-((X : ZMod p) / (D : ZMod p))).val ≤ (-((Y : ZMod p) / (D : ZMod p))).val) :
    (k * X) % (D : ℤ) ≤ (k * Y) % (D : ℤ) := by
  have hXp : X.natAbs < p := by omega
  have hYp : Y.natAbs < p := by omega
  have eX := zmod_neg_div_val_of_not_dvd hD hDp hk hX hXp
  have eY := zmod_neg_div_val_of_not_dvd hD hDp hk hY hYp
  have hleZ : (D : ℤ) * ((-((X : ZMod p) / (D : ZMod p))).val : ℤ) ≤
      (D : ℤ) * ((-((Y : ZMod p) / (D : ZMod p))).val : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by omega)
  rw [eX, eY] at hleZ
  by_contra hgt
  have hdiff : ((k * Y) % (D : ℤ) + 1) * (p : ℤ) ≤ ((k * X) % (D : ℤ)) * (p : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hdiff' : ((k * Y) % (D : ℤ)) * (p : ℤ) + (p : ℤ) ≤ ((k * X) % (D : ℤ)) * (p : ℤ) := by
    linarith
  omega

private lemma not_dvd_val_bounds {D p M : ℕ} (hD : 0 < D) {X r : ℤ} {u : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ (D : ℤ) - 1)
    (eu : (D : ℤ) * (u : ℤ) = r * (p : ℤ) - X)
    (hp : (D + 1) * (M + 4) + X.natAbs < p) :
    M + 2 < u ∧ u + M + 2 < p := by
  have hDpos : (0 : ℤ) < (D : ℤ) := by omega
  have hpZ : ((D : ℤ) + 1) * ((M : ℤ) + 4) + (X.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hXlo : -(X.natAbs : ℤ) ≤ X := by omega
  have hXhi : X ≤ (X.natAbs : ℤ) := by omega
  have h1 : (p : ℤ) ≤ r * (p : ℤ) := by nlinarith
  have h2 : r * (p : ℤ) ≤ ((D : ℤ) - 1) * (p : ℤ) := by nlinarith
  have hloZ : (D : ℤ) * ((M + 2 : ℕ) : ℤ) < (D : ℤ) * (u : ℤ) := by push_cast; nlinarith
  have hhiZ : (D : ℤ) * ((u + M + 2 : ℕ) : ℤ) < (D : ℤ) * (p : ℤ) := by push_cast; nlinarith
  have hlo : M + 2 < u := by
    have : ((M + 2 : ℕ) : ℤ) < (u : ℤ) := by nlinarith
    exact_mod_cast this
  have hhi : u + M + 2 < p := by
    have : ((u + M + 2 : ℕ) : ℤ) < (p : ℤ) := by nlinarith
    exact_mod_cast this
  exact ⟨hlo, hhi⟩

private lemma int_toNat_cast_rat {z : ℤ} (hz : 0 ≤ z) : (z.toNat : ℚ) = (z : ℚ) := by
  have h : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  exact_mod_cast h

private lemma alg_int_1 {a b c : ℤ} (hca : c ≤ a) (ha0 : a ≤ 0) (hb1 : 1 ≤ b) :
    AllHypergeomAlg (a : ℚ) (b : ℚ) (c : ℚ) := by
  have haN : ((-a).toNat : ℚ) = -(a : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
  have hbM : ((b - 1).toNat : ℚ) = (b : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
  refine alg_reducible_R2 (N := (-a).toNat) (M := (b - 1).toNat) (by linarith) (by linarith)
    (fun k hk => ?_) (fun k _ => ?_) (fun e => ?_)
  · have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hlt : (k : ℤ) + c < 0 := by omega
    intro e
    have : ((k : ℤ) + c : ℚ) = 0 := by push_cast; linarith
    have : (k : ℤ) + c = 0 := by exact_mod_cast this
    omega
  · have hpos : (0 : ℤ) < (k : ℤ) + (2 - c) := by omega
    intro e
    have : ((k : ℤ) + (2 - c) : ℚ) = 0 := by push_cast; linarith
    have : (k : ℤ) + (2 - c) = 0 := by exact_mod_cast this
    omega
  · have : c = 1 := by exact_mod_cast e
    omega

private lemma alg_int_2 {a b c : ℤ} (ha0 : a ≤ 0) (hb1 : 1 ≤ b) (hbc : b < c) :
    AllHypergeomAlg (a : ℚ) (b : ℚ) (c : ℚ) := by
  apply reflect_one_sub
  have e : (a : ℚ) + (b : ℚ) + 1 - (c : ℚ) = ((a + b + 1 - c : ℤ) : ℚ) := by push_cast; ring
  rw [e]
  exact alg_int_1 (by omega) ha0 hb1

private lemma alg_int_order {a b c : ℤ}
    (hdisj : (c ≤ a ∧ a ≤ 0 ∧ 1 ≤ b) ∨ (a ≤ 0 ∧ 1 ≤ b ∧ b < c) ∨
             (a < c ∧ c ≤ b ∧ b ≤ 0) ∨ (1 ≤ a ∧ a < c ∧ c ≤ b)) :
    AllHypergeomAlg (a : ℚ) (b : ℚ) (c : ℚ) := by
  rcases hdisj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact alg_int_1 h1 h2 h3
  · exact alg_int_2 h1 h2 h3
  · apply gauge_zero
    have e1 : (a : ℚ) + 1 - (c : ℚ) = ((a + 1 - c : ℤ) : ℚ) := by push_cast; ring
    have e2 : (b : ℚ) + 1 - (c : ℚ) = ((b + 1 - c : ℤ) : ℚ) := by push_cast; ring
    have e3 : 2 - (c : ℚ) = ((2 - c : ℤ) : ℚ) := by push_cast; ring
    rw [e1, e2, e3]
    exact alg_int_2 (by omega) (by omega) (by omega)
  · apply gauge_one; apply symm_ab
    have e1 : (c : ℚ) - (b : ℚ) = ((c - b : ℤ) : ℚ) := by push_cast; ring
    have e2 : (c : ℚ) - (a : ℚ) = ((c - a : ℤ) : ℚ) := by push_cast; ring
    rw [e1, e2]
    exact alg_int_2 (by omega) (by omega) (by omega)

private lemma check_int_order {p u v w : ℕ} {a b c : ℤ} (hab : a ≤ b)
    (hsz : a.natAbs + b.natAbs + c.natAbs + 10 < p)
    (hu : u = if a ≤ 0 then (-a).toNat else p - a.toNat)
    (hv : v = if b ≤ 0 then (-b).toNat else p - b.toNat)
    (hw : w = if c ≤ 0 then (-c).toNat else p - c.toNat)
    (hord : min u v ≤ w ∧ w < max u v) :
    (c ≤ a ∧ a ≤ 0 ∧ 1 ≤ b) ∨ (a ≤ 0 ∧ 1 ≤ b ∧ b < c) ∨
    (a < c ∧ c ≤ b ∧ b ≤ 0) ∨ (1 ≤ a ∧ a < c ∧ c ≤ b) := by
  subst hu hv hw
  rcases hord with ⟨hlo, hhi⟩
  split_ifs at hlo hhi <;> omega

private lemma alg_of_mod_p_3d {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma mb mc : ℤ} (hma : A = (D : ℤ) * ma) (hmb : B = (D : ℤ) * mb) (hmc : C = (D : ℤ) * mc) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hA_rat : (A : ℚ) / (D : ℚ) = (ma : ℚ) := by rw [hma]; push_cast; field_simp [hDneQ]
  have hB_rat : (B : ℚ) / (D : ℚ) = (mb : ℚ) := by rw [hmb]; push_cast; field_simp [hDneQ]
  have hC_rat : (C : ℚ) / (D : ℚ) = (mc : ℚ) := by rw [hmc]; push_cast; field_simp [hDneQ]
  let N₂ := 4 * (D + ma.natAbs + mb.natAbs + mc.natAbs + 10)
  obtain ⟨p, hpgt, hp_prime, _⟩ := dirichlet_prime_inv (p₀ := p₀) hD 1 N₂ (Nat.coprime_one_left D)
  have hge : max p₀ (D + 1) ≤ p := le_trans (le_max_left _ _) hpgt.le
  have hN₂ : N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpgt
  have hDp_lt : D < p := lt_of_lt_of_le (Nat.lt_succ_self D) (le_trans (le_max_right _ _) hge)
  have hsz : ma.natAbs + mb.natAbs + mc.natAbs + 10 < p := by dsimp [N₂] at hN₂; omega
  have hma_lt : ma.natAbs + 1 < p := by omega
  have hmb_lt : mb.natAbs + 1 < p := by omega
  have hmc_lt : mc.natAbs + 1 < p := by omega
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD hDp_lt
  have hi := hineq_loc p hge
  have hu := zmod_neg_div_val_of_dvd hDp hma hma_lt
  have hv := zmod_neg_div_val_of_dvd hDp hmb hmb_lt
  have hw := zmod_neg_div_val_of_dvd hDp hmc hmc_lt
  have hu' : (-((A : ZMod p) / (D : ZMod p))).val = if ma ≤ 0 then (-ma).toNat else p - ma.toNat := by
    split_ifs with h
    · exact hu.1 h
    · exact hu.2 (Int.add_one_le_iff.mpr (not_le.mp h))
  have hv' : (-((B : ZMod p) / (D : ZMod p))).val = if mb ≤ 0 then (-mb).toNat else p - mb.toNat := by
    split_ifs with h
    · exact hv.1 h
    · exact hv.2 (Int.add_one_le_iff.mpr (not_le.mp h))
  have hw' : (-((C : ZMod p) / (D : ZMod p))).val = if mc ≤ 0 then (-mc).toNat else p - mc.toNat := by
    split_ifs with h
    · exact hw.1 h
    · exact hw.2 (Int.add_one_le_iff.mpr (not_le.mp h))
  rw [hA_rat, hB_rat, hC_rat]
  rcases le_total ma mb with hab | hba
  · exact alg_int_order (check_int_order hab hsz hu' hv' hw' hi.2)
  · apply symm_ab
    have hi_swap : min (-((B : ZMod p) / (D : ZMod p))).val (-((A : ZMod p) / (D : ZMod p))).val ≤
        (-((C : ZMod p) / (D : ZMod p))).val ∧
        (-((C : ZMod p) / (D : ZMod p))).val <
        max (-((B : ZMod p) / (D : ZMod p))).val (-((A : ZMod p) / (D : ZMod p))).val := by
      simpa [min_comm, max_comm] using hi.2
    exact alg_int_order (check_int_order hba (by rwa [add_comm mb.natAbs ma.natAbs]) hv' hu' hw' hi_swap)

private lemma alg_of_mod_p_3b {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma mb : ℤ} (hma : A = (D : ℤ) * ma) (hmb : B = (D : ℤ) * mb) (hC : ¬ ((D : ℤ) ∣ C)) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hA_rat : (A : ℚ) / (D : ℚ) = (ma : ℚ) := by rw [hma]; push_cast; field_simp [hDneQ]
  have hB_rat : (B : ℚ) / (D : ℚ) = (mb : ℚ) := by rw [hmb]; push_cast; field_simp [hDneQ]
  let N₂ := (D + 1) * (ma.natAbs + mb.natAbs + 4) + C.natAbs + 10
  obtain ⟨p, hpgt, hp_prime, hkp⟩ := dirichlet_prime_inv (p₀ := p₀) hD 1 N₂ (Nat.coprime_one_left D)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hN₂ : N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpgt
  have hmul : ma.natAbs + mb.natAbs + 4 ≤ (D + 1) * (ma.natAbs + mb.natAbs + 4) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
  have hi := hineq_loc p (by omega)
  have hu := zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₂] at hN₂; omega)
  have hv := zmod_neg_div_val_of_dvd hDp hmb (by dsimp [N₂] at hN₂; omega)
  have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₂] at hN₂; omega)
  have hcpos : 1 ≤ C % (D : ℤ) ∧ C % (D : ℤ) < D :=
    ⟨by have := Int.emod_nonneg C (by omega : (D : ℤ) ≠ 0); by_contra h; exact hC (Int.dvd_of_emod_eq_zero (by omega)),
     Int.emod_lt_of_pos C (by omega)⟩
  simp only [Nat.cast_one, one_mul] at ew
  have hw_mid :=
    not_dvd_val_bounds hD hcpos.1 (by omega) ew (M := ma.natAbs + mb.natAbs) (by dsimp [N₂] at hN₂; omega)
  have hsigns : (ma ≤ 0 ∧ 1 ≤ mb) ∨ (mb ≤ 0 ∧ 1 ≤ ma) := by
    by_cases h1 : ma ≤ 0 <;> by_cases h2 : mb ≤ 0
    · exfalso; have := hu.1 h1; have := hv.1 h2; omega
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h2, by omega⟩
    · exfalso; have := hu.2 (by omega); have := hv.2 (by omega); omega
  have hC_ni := rat_not_int_of_not_dvd hD hC
  rw [hA_rat, hB_rat]
  rcases hsigns with ⟨hma0, hmb1⟩ | ⟨hmb0, hma1⟩
  · have haN : ((-ma).toNat : ℚ) = -(ma : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have hbM : ((mb - 1).toNat : ℚ) = (mb : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    exact alg_reducible_R2 (N := (-ma).toNat) (M := (mb - 1).toNat) (by linarith) (by linarith)
      (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
      (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
      (fun e => hC_ni 1 (by simpa using e))
  · apply symm_ab
    have hbN : ((-mb).toNat : ℚ) = -(mb : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have haM : ((ma - 1).toNat : ℚ) = (ma : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    exact alg_reducible_R2 (N := (-mb).toNat) (M := (ma - 1).toNat) (by linarith) (by linarith)
      (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
      (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
      (fun e => hC_ni 1 (by simpa using e))

private lemma alg_of_mod_p_3c {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma mc : ℤ} (hma : A = (D : ℤ) * ma) (hB : ¬ ((D : ℤ) ∣ B)) (hmc : C = (D : ℤ) * mc) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hA_rat : (A : ℚ) / (D : ℚ) = (ma : ℚ) := by rw [hma]; push_cast; field_simp [hDneQ]
  have hC_rat : (C : ℚ) / (D : ℚ) = (mc : ℚ) := by rw [hmc]; push_cast; field_simp [hDneQ]
  let N₂ := (D + 1) * (ma.natAbs + mc.natAbs + 4) + B.natAbs + 10
  obtain ⟨p, hpgt, hp_prime, hkp⟩ := dirichlet_prime_inv (p₀ := p₀) hD 1 N₂ (Nat.coprime_one_left D)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hN₂ : N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpgt
  have hmul : ma.natAbs + mc.natAbs + 4 ≤ (D + 1) * (ma.natAbs + mc.natAbs + 4) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
  have hi := hineq_loc p (by omega)
  have hu := zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₂] at hN₂; omega)
  have hw := zmod_neg_div_val_of_dvd hDp hmc (by dsimp [N₂] at hN₂; omega)
  have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₂] at hN₂; omega)
  have hbpos : 1 ≤ B % (D : ℤ) ∧ B % (D : ℤ) < D :=
    ⟨by have := Int.emod_nonneg B (by omega : (D : ℤ) ≠ 0); by_contra h; exact hB (Int.dvd_of_emod_eq_zero (by omega)),
     Int.emod_lt_of_pos B (by omega)⟩
  simp only [Nat.cast_one, one_mul] at ev
  have hv_mid :=
    not_dvd_val_bounds hD hbpos.1 (by omega) ev (M := ma.natAbs + mc.natAbs) (by dsimp [N₂] at hN₂; omega)
  have hB_ni := rat_not_int_of_not_dvd hD hB
  rw [hA_rat, hC_rat]
  apply reflect_one_sub
  by_cases hmc0 : mc ≤ 0
  · have hma_le : mc ≤ ma ∧ ma ≤ 0 := by
      have := hw.1 hmc0
      by_cases hma0 : ma ≤ 0
      · have := hu.1 hma0; omega
      · exfalso; have := hu.2 (by omega); omega
    have h1 : ((-ma).toNat : ℚ) = -(ma : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have h2 : ((ma - mc).toNat : ℚ) = (ma : ℚ) - (mc : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    exact alg_reducible_R1 (N := (-ma).toNat) (M := (ma - mc).toNat) (by linarith) (by linarith)
      (fun k _ e => hB_ni (-(k : ℤ) - ma - 1 + mc) (by push_cast; linarith))
      (fun k _ e => hB_ni ((k : ℤ) + 1 - ma + mc) (by push_cast; linarith))
      (fun e => hB_ni (mc - ma) (by push_cast; linarith))
  · have hma_ge : 1 ≤ ma ∧ ma < mc := by
      have := hw.2 (by omega)
      by_cases hma0 : ma ≤ 0
      · exfalso; have := hu.1 hma0; omega
      · have := hu.2 (by omega); omega
    apply gauge_one; apply symm_ab
    have h1 : ((mc - ma - 1).toNat : ℚ) = (mc : ℚ) - (ma : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have h2 : ((ma - 1).toNat : ℚ) = (ma : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    exact alg_reducible_R1 (N := (mc - ma - 1).toNat) (M := (ma - 1).toNat) (by linarith) (by linarith)
      (fun k _ e => hB_ni (-(k : ℤ) - ma - 1 + mc) (by push_cast; linarith))
      (fun k _ e => hB_ni ((k : ℤ) + 1 - ma + mc) (by push_cast; linarith))
      (fun e => hB_ni (mc - ma) (by push_cast; linarith))

private lemma alg_of_mod_p_3a_neg {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma : ℤ} (hma : A = (D : ℤ) * ma) (hma0 : ma ≤ 0) (hB : ¬ ((D : ℤ) ∣ B)) (hC : ¬ ((D : ℤ) ∣ C)) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hA_rat : (A : ℚ) / (D : ℚ) = (ma : ℚ) := by rw [hma]; push_cast; field_simp [hDneQ]
  let N₀ : ℕ := 4 * (D + A.natAbs + B.natAbs + C.natAbs + 10)
  let N₁ : ℕ := (D + 1) * (ma.natAbs + 4) + A.natAbs + B.natAbs + C.natAbs + 10
  have hmul : ma.natAbs + 4 ≤ (D + 1) * (ma.natAbs + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have hdirichlet := dirichlet_prime_inv (p₀ := p₀) hD
  have hboth_le_dvd := @both_le_dvd D hD
  have hC_ni := rat_not_int_of_not_dvd hD hC
  by_cases hT : True
  · have hle_k : ∀ k : ℕ, k.Coprime D → (k * C) % (D : ℤ) ≤ (k * B) % (D : ℤ) := by
      intro k hk
      obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet k (max N₀ N₁) hk
      haveI : Fact p.Prime := ⟨hp_prime⟩
      have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
      have hi := hineq_loc p (by omega)
      have hN₁ : N₁ < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpgt
      have hu := (zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₁] at hN₁; omega)).1 hma0
      have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hN₁; omega)
      have hkc_pos : 1 ≤ ((k : ℤ) * C) % (D : ℤ) := by
        have hge := Int.emod_nonneg ((k : ℤ) * C) (by omega : (D : ℤ) ≠ 0)
        by_contra h0
        have hcZ : IsCoprime (D : ℤ) (k : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hk.symm)
        exact hC (hcZ.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero (by omega)))
      have hkc_lt : ((k : ℤ) * C) % (D : ℤ) ≤ (D : ℤ) - 1 := by
        have := Int.emod_lt_of_pos ((k : ℤ) * C) (by omega : (0 : ℤ) < D); omega
      have hw_b := not_dvd_val_bounds hD hkc_pos hkc_lt ew (M := ma.natAbs) (by dsimp [N₁] at hN₁; omega)
      have hu_lt_w : (-((A : ZMod p) / (D : ZMod p))).val < (-((C : ZMod p) / (D : ZMod p))).val := by omega
      have hw_lt_v : (-((C : ZMod p) / (D : ZMod p))).val ≤ (-((B : ZMod p) / (D : ZMod p))).val := by omega
      exact mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hC hB hw_lt_v
    obtain ⟨mcb, hmcb⟩ := hboth_le_dvd hC hB hle_k
    obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet 1 (max N₀ N₁) (Nat.coprime_one_left D)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
    have hi := hineq_loc p (by omega)
    have hN₁ : N₁ < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpgt
    have hu := (zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₁] at hN₁; omega)).1 hma0
    have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₁] at hN₁; omega)
    have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hN₁; omega)
    have hmod_eq : ((1 : ℕ) * B) % (D : ℤ) = ((1 : ℕ) * C) % (D : ℤ) := by
      simp only [Nat.cast_one, one_mul]
      have : B = C + (D : ℤ) * mcb := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hc_pos : 1 ≤ ((1 : ℕ) * C) % (D : ℤ) := by
      simp only [Nat.cast_one, one_mul]
      have := Int.emod_nonneg C (by omega : (D : ℤ) ≠ 0)
      by_contra h0; exact hC (Int.dvd_of_emod_eq_zero (by omega))
    have hc_lt : ((1 : ℕ) * C) % (D : ℤ) ≤ (D : ℤ) - 1 := by
      have := Int.emod_lt_of_pos ((1 : ℕ) * C) (by omega : (0 : ℤ) < D); omega
    have hw_b := not_dvd_val_bounds hD hc_pos hc_lt ew (M := ma.natAbs) (by dsimp [N₁] at hN₁; omega)
    have hu_lt_w : (-((A : ZMod p) / (D : ZMod p))).val < (-((C : ZMod p) / (D : ZMod p))).val := by omega
    have hw_lt_v : (-((C : ZMod p) / (D : ZMod p))).val < (-((B : ZMod p) / (D : ZMod p))).val := by omega
    have hmcb_neg : mcb ≤ -1 := by
      have : (D : ℤ) * ((-((C : ZMod p) / (D : ZMod p))).val : ℤ) <
          (D : ℤ) * ((-((B : ZMod p) / (D : ZMod p))).val : ℤ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hw_lt_v) (by omega)
      rw [ew, ev, hmod_eq] at this
      nlinarith
    rw [hA_rat]
    have haN : ((-ma).toNat : ℚ) = -(ma : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have h1Q : ((-mcb - 1).toNat : ℚ) = -(mcb : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have hQ : (B : ℚ) - (C : ℚ) = (D : ℚ) * (mcb : ℚ) := by exact_mod_cast hmcb
    exact alg_reducible_R1 (N := (-ma).toNat) (M := (-mcb - 1).toNat) (by linarith)
      (by rw [h1Q]; field_simp [hDneQ]; linarith)
      (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
      (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
      (fun e => hC_ni 1 (by simpa using e))
  · exact (hT trivial).elim

private lemma alg_of_mod_p_3a_pos {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma : ℤ} (hma : A = (D : ℤ) * ma) (hma0 : ¬ ma ≤ 0) (hB : ¬ ((D : ℤ) ∣ B)) (hC : ¬ ((D : ℤ) ∣ C)) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hA_rat : (A : ℚ) / (D : ℚ) = (ma : ℚ) := by rw [hma]; push_cast; field_simp [hDneQ]
  let N₀ : ℕ := 4 * (D + A.natAbs + B.natAbs + C.natAbs + 10)
  let N₁ : ℕ := (D + 1) * (ma.natAbs + 4) + A.natAbs + B.natAbs + C.natAbs + 10
  have hmul : ma.natAbs + 4 ≤ (D + 1) * (ma.natAbs + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have hdirichlet := dirichlet_prime_inv (p₀ := p₀) hD
  have hboth_le_dvd := @both_le_dvd D hD
  have hC_ni := rat_not_int_of_not_dvd hD hC
  by_cases hT : True
  · have hle_k : ∀ k : ℕ, k.Coprime D → (k * B) % (D : ℤ) ≤ (k * C) % (D : ℤ) := by
      intro k hk
      obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet k (max N₀ N₁) hk
      haveI : Fact p.Prime := ⟨hp_prime⟩
      have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
      have hi := hineq_loc p (by omega)
      have hN₁ : N₁ < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpgt
      have hu := (zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₁] at hN₁; omega)).2 (by omega)
      have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hN₁; omega)
      have hkc_pos : 1 ≤ ((k : ℤ) * C) % (D : ℤ) := by
        have hge := Int.emod_nonneg ((k : ℤ) * C) (by omega : (D : ℤ) ≠ 0)
        by_contra h0
        have hcZ : IsCoprime (D : ℤ) (k : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hk.symm)
        exact hC (hcZ.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero (by omega)))
      have hkc_lt : ((k : ℤ) * C) % (D : ℤ) ≤ (D : ℤ) - 1 := by
        have := Int.emod_lt_of_pos ((k : ℤ) * C) (by omega : (0 : ℤ) < D); omega
      have hw_b := not_dvd_val_bounds hD hkc_pos hkc_lt ew (M := ma.natAbs) (by dsimp [N₁] at hN₁; omega)
      have hw_lt_u : (-((C : ZMod p) / (D : ZMod p))).val < (-((A : ZMod p) / (D : ZMod p))).val := by omega
      have hv_le_w : (-((B : ZMod p) / (D : ZMod p))).val ≤ (-((C : ZMod p) / (D : ZMod p))).val := by omega
      exact mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hB hC hv_le_w
    obtain ⟨mcb, hmcb⟩ := hboth_le_dvd hB hC hle_k
    obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet 1 (max N₀ N₁) (Nat.coprime_one_left D)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
    have hi := hineq_loc p (by omega)
    have hN₁ : N₁ < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpgt
    have hu := (zmod_neg_div_val_of_dvd hDp hma (by dsimp [N₁] at hN₁; omega)).2 (by omega)
    have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₁] at hN₁; omega)
    have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hN₁; omega)
    have hmod_eq : ((1 : ℕ) * C) % (D : ℤ) = ((1 : ℕ) * B) % (D : ℤ) := by
      simp only [Nat.cast_one, one_mul]
      have : C = B + (D : ℤ) * mcb := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hkc_pos : 1 ≤ ((1 : ℕ) * C) % (D : ℤ) := by
      simp only [Nat.cast_one, one_mul]
      have := Int.emod_nonneg C (by omega : (D : ℤ) ≠ 0)
      by_contra h0; exact hC (Int.dvd_of_emod_eq_zero (by omega))
    have hkc_lt : ((1 : ℕ) * C) % (D : ℤ) ≤ (D : ℤ) - 1 := by
      have := Int.emod_lt_of_pos ((1 : ℕ) * C) (by omega : (0 : ℤ) < D); omega
    have hw_b := not_dvd_val_bounds hD hkc_pos hkc_lt ew (M := ma.natAbs) (by dsimp [N₁] at hN₁; omega)
    have hw_lt_u : (-((C : ZMod p) / (D : ZMod p))).val < (-((A : ZMod p) / (D : ZMod p))).val := by omega
    have hv_le_w : (-((B : ZMod p) / (D : ZMod p))).val ≤ (-((C : ZMod p) / (D : ZMod p))).val := by omega
    have hmcb_le : mcb ≤ 0 := by
      have : (D : ℤ) * ((-((B : ZMod p) / (D : ZMod p))).val : ℤ) ≤
          (D : ℤ) * ((-((C : ZMod p) / (D : ZMod p))).val : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hv_le_w) (by omega)
      rw [ew, ev, hmod_eq] at this
      nlinarith
    rw [hA_rat]
    apply gauge_one; apply symm_ab
    have h1Q : ((-mcb).toNat : ℚ) = -(mcb : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    have hQ : (C : ℚ) - (B : ℚ) = (D : ℚ) * (mcb : ℚ) := by exact_mod_cast hmcb
    have haM : ((ma - 1).toNat : ℚ) = (ma : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
    exact alg_reducible_R1 (N := (-mcb).toNat) (M := (ma - 1).toNat)
      (by rw [h1Q]; field_simp [hDneQ]; linarith) (by linarith)
      (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
      (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
      (fun e => hC_ni 1 (by simpa using e))
  · exact (hT trivial).elim

private lemma alg_of_mod_p_3a {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    {ma : ℤ} (hma : A = (D : ℤ) * ma) (hB : ¬ ((D : ℤ) ∣ B)) (hC : ¬ ((D : ℤ) ∣ C)) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  by_cases hma0 : ma ≤ 0
  · exact alg_of_mod_p_3a_neg (p₀ := p₀) hD A B C hineq_loc hma hma0 hB hC
  · exact alg_of_mod_p_3a_pos (p₀ := p₀) hD A B C hineq_loc hma hma0 hB hC

private lemma alg_of_mod_p_dvd_A {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hineq_loc : ModPIneq D p₀ A B C)
    (hA : (D : ℤ) ∣ A) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  obtain ⟨ma, hma⟩ := hA
  by_cases hB : (D : ℤ) ∣ B
  · obtain ⟨mb, hmb⟩ := hB
    by_cases hC : (D : ℤ) ∣ C
    · obtain ⟨mc, hmc⟩ := hC
      exact alg_of_mod_p_3d (p₀ := p₀) hD A B C hineq_loc hma hmb hmc
    · exact alg_of_mod_p_3b (p₀ := p₀) hD A B C hineq_loc hma hmb hC
  · by_cases hC : (D : ℤ) ∣ C
    · obtain ⟨mc, hmc⟩ := hC
      exact alg_of_mod_p_3c (p₀ := p₀) hD A B C hineq_loc hma hB hmc
    · exact alg_of_mod_p_3a (p₀ := p₀) hD A B C hineq_loc hma hB hC

private lemma alg_of_mod_p_dvd_CA {D p₀ : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hA : ¬ ((D : ℤ) ∣ A)) (hB : ¬ ((D : ℤ) ∣ B)) (hC : ¬ ((D : ℤ) ∣ C))
    (hineq_loc : ModPIneq D p₀ A B C)
    (hCA : (D : ℤ) ∣ (C - A)) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let N₀ : ℕ := 4 * (D + A.natAbs + B.natAbs + C.natAbs + 10)
  have hdirichlet := dirichlet_prime_inv (p₀ := p₀) hD
  have hboth_le_dvd := @both_le_dvd D hD
  cases hCA with
  | intro mca hmca =>
    let N₁ := 4 * (D + A.natAbs + B.natAbs + C.natAbs + 10)
    have hC_ni := rat_not_int_of_not_dvd hD hC
    have hu_sub_w : ∀ {k p : ℕ} [Fact p.Prime], N₁ < p → ¬ p ∣ D → (k : ZMod D) * (p : ZMod D) = 1 →
        ((-((A : ZMod p) / (D : ZMod p))).val : ℤ) - ((-((C : ZMod p) / (D : ZMod p))).val : ℤ) = mca := by
      intro k p _ hpN hDp hkp
      have eu := zmod_neg_div_val_of_not_dvd hD hDp hkp hA (by dsimp [N₁] at hpN; omega)
      have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hpN; omega)
      have hmod_eq : ((k : ℤ) * C) % (D : ℤ) = ((k : ℤ) * A) % (D : ℤ) := by
        have : (k : ℤ) * C = (k : ℤ) * A + (D : ℤ) * (k * mca) := by linear_combination (k : ℤ) * hmca
        rw [this, Int.add_mul_emod_self_left]
      have hdiff : (D : ℤ) * (((-((A : ZMod p) / (D : ZMod p))).val : ℤ) -
          ((-((C : ZMod p) / (D : ZMod p))).val : ℤ)) = (D : ℤ) * mca := by
        rw [mul_sub, eu, ew, hmod_eq]; linarith
      exact mul_left_cancel₀ (by omega : (D : ℤ) ≠ 0) hdiff
    by_cases hmca_le : mca ≤ 0
    · -- u_p ≤ w_p always → w_p < v_p for all k → D ∣ (C - B) with C - B ≥ D → gauge_one → R2!
      have hle_k : ∀ k : ℕ, k.Coprime D → (k * C) % (D : ℤ) ≤ (k * B) % (D : ℤ) := by
        intro k hk
        obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet k (max N₀ N₁) hk
        haveI : Fact p.Prime := ⟨hp_prime⟩
        have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
        have hi := hineq_loc p (by omega)
        have huw := hu_sub_w (by omega) hDp hkp
        have hw_le_v : (-((C : ZMod p) / (D : ZMod p))).val ≤ (-((B : ZMod p) / (D : ZMod p))).val := by omega
        exact mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hC hB hw_le_v
      obtain ⟨mbc, hmbc⟩ := hboth_le_dvd hC hB hle_k
      obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet 1 (max N₀ N₁) (Nat.coprime_one_left D)
      haveI : Fact p.Prime := ⟨hp_prime⟩
      have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
      have hi := hineq_loc p (by omega)
      have huw := hu_sub_w (by omega) hDp hkp
      have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₁] at hpgt; omega)
      have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hpgt; omega)
      have hmod_eq : ((1 : ℕ) * B) % (D : ℤ) = ((1 : ℕ) * C) % (D : ℤ) := by
        simp only [Nat.cast_one, one_mul]
        have : B = C + (D : ℤ) * mbc := by linarith
        rw [this, Int.add_mul_emod_self_left]
      have hmbc_neg : mbc ≤ -1 := by
        have hw_lt_v : (-((C : ZMod p) / (D : ZMod p))).val < (-((B : ZMod p) / (D : ZMod p))).val := by omega
        have : (D : ℤ) * ((-((C : ZMod p) / (D : ZMod p))).val : ℤ) <
            (D : ℤ) * ((-((B : ZMod p) / (D : ZMod p))).val : ℤ) :=
          mul_lt_mul_of_pos_left (by exact_mod_cast hw_lt_v) (by omega)
        rw [ew, ev, hmod_eq] at this; nlinarith
      apply gauge_one
      have h1Q : ((-mca).toNat : ℚ) = -(mca : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
      have h2Q : ((-mbc - 1).toNat : ℚ) = -(mbc : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
      have hQ1 : (C : ℚ) - (A : ℚ) = (D : ℚ) * (mca : ℚ) := by exact_mod_cast hmca
      have hQ2 : (B : ℚ) - (C : ℚ) = (D : ℚ) * (mbc : ℚ) := by exact_mod_cast hmbc
      exact alg_reducible_R2 (N := (-mca).toNat) (M := (-mbc - 1).toNat)
        (by rw [h1Q]; field_simp [hDneQ]; linarith)
        (by rw [h2Q]; field_simp [hDneQ]; linarith)
        (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
        (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
        (fun e => hC_ni 1 (by simpa using e))
    · -- mca ≥ 1 → w_p < u_p always → v_p ≤ w_p for all k → D ∣ (C - B) with C - B ≤ 0 → gauge_one + symm_ab → R2!
      have hle_k : ∀ k : ℕ, k.Coprime D → (k * B) % (D : ℤ) ≤ (k * C) % (D : ℤ) := by
        intro k hk
        obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet k (max N₀ N₁) hk
        haveI : Fact p.Prime := ⟨hp_prime⟩
        have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
        have hi := hineq_loc p (by omega)
        have huw := hu_sub_w (by omega) hDp hkp
        have hv_le_w : (-((B : ZMod p) / (D : ZMod p))).val ≤ (-((C : ZMod p) / (D : ZMod p))).val := by omega
        exact mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hB hC hv_le_w
      obtain ⟨mcb, hmcb⟩ := hboth_le_dvd hB hC hle_k
      obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet 1 (max N₀ N₁) (Nat.coprime_one_left D)
      haveI : Fact p.Prime := ⟨hp_prime⟩
      have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
      have hi := hineq_loc p (by omega)
      have huw := hu_sub_w (by omega) hDp hkp
      have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₁] at hpgt; omega)
      have ew := zmod_neg_div_val_of_not_dvd hD hDp hkp hC (by dsimp [N₁] at hpgt; omega)
      have hmod_eq : ((1 : ℕ) * C) % (D : ℤ) = ((1 : ℕ) * B) % (D : ℤ) := by
        simp only [Nat.cast_one, one_mul]
        have : C = B + (D : ℤ) * mcb := by linarith
        rw [this, Int.add_mul_emod_self_left]
      have hmcb_le : mcb ≤ 0 := by
        have hv_le_w : (-((B : ZMod p) / (D : ZMod p))).val ≤ (-((C : ZMod p) / (D : ZMod p))).val := by omega
        have : (D : ℤ) * ((-((B : ZMod p) / (D : ZMod p))).val : ℤ) ≤
            (D : ℤ) * ((-((C : ZMod p) / (D : ZMod p))).val : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hv_le_w) (by omega)
        rw [ew, ev, hmod_eq] at this; nlinarith
      apply gauge_one; apply symm_ab
      have h1Q : ((-mcb).toNat : ℚ) = -(mcb : ℚ) := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
      have h2Q : ((mca - 1).toNat : ℚ) = (mca : ℚ) - 1 := by rw [int_toNat_cast_rat (by omega)]; push_cast; ring
      have hQ1 : (C : ℚ) - (B : ℚ) = (D : ℚ) * (mcb : ℚ) := by exact_mod_cast hmcb
      have hQ2 : (C : ℚ) - (A : ℚ) = (D : ℚ) * (mca : ℚ) := by exact_mod_cast hmca
      exact alg_reducible_R2 (N := (-mcb).toNat) (M := (mca - 1).toNat)
        (by rw [h1Q]; field_simp [hDneQ]; linarith)
        (by rw [h2Q]; field_simp [hDneQ]; linarith)
        (fun k _ e => hC_ni (-(k : ℤ)) (by push_cast; linarith))
        (fun k _ e => hC_ni ((k : ℤ) + 2) (by push_cast; linarith))
        (fun e => hC_ni 1 (by simpa using e))

/-- Master unconditional converse theorem for D02 #12:
mod-$p$ full-rank polynomial solutions for all sufficiently large primes `p`
imply `AllHypergeomAlg (A/D) (B/D) (C/D)` unconditionally! -/
theorem allHypergeomAlg_of_mod_p_sols {D : ℕ} (hD : 0 < D) (A B C : ℤ)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0) :
    AllHypergeomAlg ((A : ℚ) / (D : ℚ)) ((B : ℚ) / (D : ℚ)) ((C : ℚ) / (D : ℚ)) := by
  obtain ⟨p₀, hp₀⟩ := hmod
  have hineq := mod_p_ineq_from_hmod hD A B C hp₀
  have hdirichlet := dirichlet_prime_inv (p₀ := p₀) hD
  let N₀ : ℕ := 4 * (D + A.natAbs + B.natAbs + C.natAbs + 10)
  by_cases hA : (D : ℤ) ∣ A
  · exact alg_of_mod_p_dvd_A (p₀ := p₀) hD A B C hineq hA
  by_cases hB : (D : ℤ) ∣ B
  · apply symm_ab
    refine alg_of_mod_p_dvd_A (p₀ := p₀) hD B A C (fun p _ hge => ?_) hB
    have hi := hineq p hge
    simpa [min_comm, max_comm] using hi
  by_cases hC : (D : ℤ) ∣ C
  · -- Impossible: ¬ D ∣ A ∧ ¬ D ∣ B ∧ D ∣ C contradicts hineq at huge p ≡ 1 (mod D)!
    exfalso
    obtain ⟨mc, hmc⟩ := hC
    let N₂ := (D + 1) * (mc.natAbs + 4) + A.natAbs + B.natAbs + 10
    obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet 1 N₂ (Nat.coprime_one_left D)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
    have hi := hineq p (by omega)
    have hN₂ : N₂ < p := lt_of_le_of_lt (le_max_right _ _) hpgt
    have hmul : mc.natAbs + 4 ≤ (D + 1) * (mc.natAbs + 4) := Nat.le_mul_of_pos_left _ (by omega)
    have eu := zmod_neg_div_val_of_not_dvd hD hDp hkp hA (by dsimp [N₂] at hN₂; omega)
    have ev := zmod_neg_div_val_of_not_dvd hD hDp hkp hB (by dsimp [N₂] at hN₂; omega)
    have hw := zmod_neg_div_val_of_dvd hDp hmc (by dsimp [N₂] at hN₂; omega)
    simp only [Nat.cast_one, one_mul] at eu ev
    have hApos : 1 ≤ A % (D : ℤ) ∧ A % (D : ℤ) < D :=
      ⟨by have := Int.emod_nonneg A (by omega : (D : ℤ) ≠ 0); by_contra h; exact hA (Int.dvd_of_emod_eq_zero (by omega)),
       Int.emod_lt_of_pos A (by omega)⟩
    have hBpos : 1 ≤ B % (D : ℤ) ∧ B % (D : ℤ) < D :=
      ⟨by have := Int.emod_nonneg B (by omega : (D : ℤ) ≠ 0); by_contra h; exact hB (Int.dvd_of_emod_eq_zero (by omega)),
       Int.emod_lt_of_pos B (by omega)⟩
    have hu_b := not_dvd_val_bounds hD hApos.1 (by omega) eu (M := mc.natAbs) (by dsimp [N₂] at hN₂; omega)
    have hv_b := not_dvd_val_bounds hD hBpos.1 (by omega) ev (M := mc.natAbs) (by dsimp [N₂] at hN₂; omega)
    by_cases hmc0 : mc ≤ 0
    · have := hw.1 hmc0; omega
    · have := hw.2 (by omega); omega
  by_cases hCA : (D : ℤ) ∣ (C - A)
  · exact alg_of_mod_p_dvd_CA (p₀ := p₀) hD A B C hA hB hC hineq hCA
  by_cases hCB : (D : ℤ) ∣ (C - B)
  · apply symm_ab
    refine alg_of_mod_p_dvd_CA (p₀ := p₀) hD B A C hB hA hC (fun p _ hge => ?_) hCB
    have hi := hineq p hge
    simpa [min_comm, max_comm] using hi
  -- Finally: Irreducible case! Prove HypergeomInterlaces D A B C and call allHypergeomAlg_of_interlacing!
  have hI : HypergeomInterlaces D A B C := by
    have hD2 : 2 ≤ D := by
      by_contra hlt; have hD1 : D = 1 := by omega
      subst hD1; exact hA (one_dvd A)
    refine ⟨hD2, hA, hB, hC, fun k hk => ?_⟩
    obtain ⟨p, hpgt, hp_prime, hkp⟩ := hdirichlet k N₀ hk
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hDp : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
    have hi := hineq p (by omega)
    have hne_mod : ∀ X Y : ℤ, ¬ ((D : ℤ) ∣ (X - Y)) → (k * X) % (D : ℤ) ≠ (k * Y) % (D : ℤ) := by
      intro X Y hnd he
      apply hnd
      have hdivX := Int.emod_add_mul_ediv ((k : ℤ) * X) (D : ℤ)
      have hdivY := Int.emod_add_mul_ediv ((k : ℤ) * Y) (D : ℤ)
      have hdvd : (D : ℤ) ∣ (k : ℤ) * (X - Y) := ⟨(k * X) / D - (k * Y) / D, by linarith⟩
      have hcZ : IsCoprime (D : ℤ) (k : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hk.symm)
      exact hcZ.dvd_of_dvd_mul_left hdvd
    have hne_CA := hne_mod C A hCA
    have hne_CB := hne_mod C B hCB
    have hlo : min ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ)) ≤ (k * C) % (D : ℤ) := by
      rw [min_le_iff]
      rcases min_le_iff.mp hi.2.1 with h | h
      · exact Or.inl (mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hA hC h)
      · exact Or.inr (mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hB hC h)
    have hhi : (k * C) % (D : ℤ) ≤ max ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ)) := by
      rw [le_max_iff]
      rcases lt_max_iff.mp hi.2.2 with h | h
      · exact Or.inl (mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hC hA h.le)
      · exact Or.inr (mod_le_of_val_le hD (by dsimp [N₀] at hpgt; omega) hDp hkp hC hB h.le)
    constructor
    · rw [min_lt_iff]; rw [min_le_iff] at hlo
      rcases hlo with h | h
      · exact Or.inl (lt_of_le_of_ne h hne_CA.symm)
      · exact Or.inr (lt_of_le_of_ne h hne_CB.symm)
    · rw [lt_max_iff]; rw [le_max_iff] at hhi
      rcases hhi with h | h
      · exact Or.inl (lt_of_le_of_ne h hne_CA)
      · exact Or.inr (lt_of_le_of_ne h hne_CB)
  exact allHypergeomAlg_of_interlacing hI

end D02Gauss
