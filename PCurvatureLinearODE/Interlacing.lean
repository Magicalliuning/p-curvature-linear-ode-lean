/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.GaussBlocks
import PCurvatureLinearODE.Residues

/-!
The sufficient direction of the Gauss residue criterion at the level of
polynomial solutions modulo p. We give a uniform explicit prime threshold.
-/
open Polynomial Matrix
noncomputable section
namespace PCurvatureLinearODE

/-- Integer-cleared coefficients of the Gauss hypergeometric differential equation with rational
parameters $\alpha = A/D$, $\beta = B/D$, $\gamma = C/D$ ($D > 0$):
$$D^2 z(1 - z) y'' + D (C - (A + B + D) z) y' - A B y = 0.$$ -/
noncomputable def hypergeomCoeff (D : ℕ) (A B C : ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C (-A * B)
  | 1 => Polynomial.C (D : ℤ) * (Polynomial.C C - Polynomial.C (A + B + D) * Polynomial.X)
  | 2 => Polynomial.C ((D : ℤ) ^ 2) * (Polynomial.X * (1 - Polynomial.X))
  | _ => 0

/-- The Beukers–Heckman / Schwarz residue interlacing condition for rational parameters
$\alpha = A/D$, $\beta = B/D$, $\gamma = C/D$: $D \ge 2$, none of $A, B, C$ is divisible by $D$,
and for every unit $k$ modulo $D$, the residue $(k C) \bmod D$ strictly lies between
$(k A) \bmod D$ and $(k B) \bmod D$. -/
def HypergeomInterlaces (D : ℕ) (A B C : ℤ) : Prop :=
  2 ≤ D ∧ ¬ ((D : ℤ) ∣ A) ∧ ¬ ((D : ℤ) ∣ B) ∧ ¬ ((D : ℤ) ∣ C) ∧
  ∀ k : ℕ, Nat.Coprime k D →
    min ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ)) < (k * C) % (D : ℤ) ∧
    (k * C) % (D : ℤ) < max ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ))

/-- Arithmetic lift for `HypergeomInterlaces`: for any prime `p` sufficiently large,
the residues of `-A/D, -B/D, -C/D` in `{0, ..., p-1}` satisfy strict interlacing
`min u v < w < max u v < p`. -/
lemma interlacing_lifts_mod_p {D : ℕ} {A B C : ℤ}
    (hI : HypergeomInterlaces D A B C) :
    let B₀ := D + A.natAbs + B.natAbs + C.natAbs + 1
    ∀ p : ℕ, B₀ ≤ p → p.Prime →
      ∃ u v w : ℕ,
        u < p ∧ v < p ∧ w < p ∧
        ((D : ZMod p) * (u : ZMod p) + (A : ZMod p) = 0) ∧
        ((D : ZMod p) * (v : ZMod p) + (B : ZMod p) = 0) ∧
        ((D : ZMod p) * (w : ZMod p) + (C : ZMod p) = 0) ∧
        min u v < w ∧ w < max u v := by
  obtain ⟨hD, hA, hB, hC, inter⟩ := hI
  intro bound p hp hp'
  dsimp [bound] at hp
  have hd : 0 < D := by omega
  have cop : Nat.Coprime p D := hp'.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hd (by omega))
  obtain ⟨k, hk, hkp⟩ := Residues.inverse cop
  obtain ⟨u, hu, eu, au⟩ := Residues.lift hd hkp A hA (by omega)
  obtain ⟨v, hv, ev, bv⟩ := Residues.lift hd hkp B hB (by omega)
  obtain ⟨w, hw, ew, cw⟩ := Residues.lift hd hkp C hC (by omega)
  obtain ⟨lo, hi⟩ := inter k hk
  refine ⟨u, v, w, hu, hv, hw, au, bv, cw, ?_, ?_⟩
  · rw [min_lt_iff] at lo ⊢
    exact lo.imp (Residues.compare eu ew (by omega)) (Residues.compare ev ew (by omega))
  · rw [lt_max_iff] at hi ⊢
    exact hi.imp (Residues.compare ew eu (by omega)) (Residues.compare ew ev (by omega))

private lemma scale {p : ℕ} (D : ℕ) (A B C : ℤ) (a b c : ZMod p)
    (ha : (A : ZMod p) = D * a) (hb : (B : ZMod p) = D * b) (hc : (C : ZMod p) = D * c)
    (z : (ZMod p)[X])
    (hz : X * (1 - X) * derivative^[2] z +
      (Polynomial.C c - Polynomial.C (a + b + 1) * X) * derivative z +
      Polynomial.C (-a * b) * z = 0) :
    ∑ i ∈ Finset.range 3, (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          derivative^[i] z = 0 := by
  have h := congrArg (Polynomial.C ((D : ZMod p) ^ 2) * ·) hz
  rw [mul_zero] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← h]
  simp only [hypergeomCoeff, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Int.coe_castRingHom,
    Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    ha, hb, hc, Function.iterate_zero, Function.iterate_one, id_eq]
  simp only [map_mul, map_add, map_neg, map_pow, map_one]
  ring

/-- **Unconditional Mod-$p$ Polynomial Basis Theorem under Interlacing**:
If `HypergeomInterlaces D A B C` holds, then for all sufficiently large primes `p`, the reduced
Gauss hypergeometric ODE modulo `p` admits two explicit polynomial solutions in `(ZMod p)[X]`
with nonzero Wronskian determinant. -/
theorem hypergeom_mod_p_basis_of_interlacing
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0 := by
  let B₀ := D + A.natAbs + B.natAbs + C.natAbs + 1
  refine ⟨B₀, fun p hp_ge hp_prime => ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨u, v, w, hup, hvp, hwp, hu_mod, hv_mod, hw_mod, hmin, hmax⟩ :=
    interlacing_lifts_mod_p hI p hp_ge hp_prime
  have htwo : ∃ y : Fin 2 → (ZMod p)[X],
      (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin 2,
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative^[2] (y j) +
        (Polynomial.C (-(w : ZMod p)) -
          Polynomial.C (-(u : ZMod p) + -(v : ZMod p) + 1) * Polynomial.X) *
          Polynomial.derivative (y j) +
        Polynomial.C (-(-(u : ZMod p)) * -(v : ZMod p)) * (y j) = 0 := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv] at hmin
      rw [max_eq_right huv] at hmax
      exact exists_two_hypergeom_sols_mod_p hmin hmax hvp
    · rw [min_eq_right hvu] at hmin
      rw [max_eq_left hvu] at hmax
      obtain ⟨y, hdet, hsol⟩ := exists_two_hypergeom_sols_mod_p (p := p) hmin hmax hup
      refine ⟨y, hdet, fun j => ?_⟩
      have e : -(-(u : ZMod p)) * -(v : ZMod p) = -(-(v : ZMod p)) * -(u : ZMod p) := by ring
      rw [e, add_comm (-(u : ZMod p)) (-(v : ZMod p))]
      exact hsol j
  obtain ⟨y, hdet, hsol⟩ := htwo
  refine ⟨y, hdet, fun j => scale D A B C (-(u : ZMod p)) (-(v : ZMod p)) (-(w : ZMod p))
    ?_ ?_ ?_ (y j) (hsol j)⟩
  · rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hu_mod
  · rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hv_mod
  · rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hw_mod

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.interlacing_lifts_mod_p
#print axioms PCurvatureLinearODE.hypergeom_mod_p_basis_of_interlacing
