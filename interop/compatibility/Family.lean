/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The original D02 statements use the predicates of The Formal Conjectures
Authors and constantterm/gln. This file keeps the archived quantifiers and
removes the explicit criterion parameter from each of the 14 conclusions.
-/
module

import compatibility.Upstream
import PCurvatureLinearODE.ChallengeAudit

/-!
One input to the entire D02 algebraicity family. This adapter only imports
the real statement module. Its input still has to be supplied by a proof.
The scalar branch goes through our checked scalar transfer.
-/

namespace D02Audit.PCurvatureLinearODE
open Polynomial Matrix
open scoped PowerSeries

private theorem matchHigher {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    PCurvatureTheory.higher q A n = _root_.PCurvatureTheory.higher q A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PCurvatureTheory.higher, _root_.PCurvatureTheory.higher, ih]

theorem matchSystem : PCurvatureTheory.Grothendieck ↔ _root_.PCurvatureTheory.Grothendieck := by
  unfold PCurvatureTheory.Grothendieck PCurvatureTheory.ZeroCurvature
  simp only [matchHigher]
  exact Iff.rfl

structure AlgebraicityFamily : Prop where
  linear_lam_litt_full_rank_system_omega :
    ∀ {r : ℕ}
    (q : ℚ[X]) (hq : q ≠ 0) (A : Matrix (Fin r) (Fin r) ℚ[X])
    (Y : Matrix (Fin r) (Fin r) (PowerSeries ℚ)) (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, (q : PowerSeries ℚ) * PowerSeries.derivative (Y i j) =
      ∑ l, (A i l : PowerSeries ℚ) * Y l j)
    (ω : Nat.Primes → ℤ) (hω_sup : LamLitt.omegaSuperlinear ω)
    (hω_int : ∀ i j, LamLitt.omegaIntegral ω (PowerSeries.coeff · (Y i j))),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : Fin r → L⟦X⟧),
      (∀ i, (Polynomial.taylor s (q.map (Rat.castHom L)) : L⟦X⟧) *
          PowerSeries.derivative (R := L) (y i) =
        ∑ l, (Polynomial.taylor s ((A i l).map (Rat.castHom L)) : L⟦X⟧) * y l) →
      ∀ i, IsAlgebraic L[X] (y i)
  linear_lam_litt_full_rank_scalar_omega :
    ∀ {r : ℕ}
    (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (f : Fin r → PowerSeries ℚ)
    (hsol : ∀ j : Fin r, LamLitt.IsSolutionOfLinearODE r a (f j))
    (hwronsk : (Matrix.of fun i j : Fin r => PowerSeries.derivative^[i.val] (f j)).det ≠ 0)
    (ω : Nat.Primes → ℤ) (hω_sup : LamLitt.omegaSuperlinear ω)
    (hω_int : ∀ j : Fin r, LamLitt.omegaIntegral ω (PowerSeries.coeff · (f j))),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L⟦X⟧) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  linear_lam_litt_order_one_omega :
    ∀ (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)),
    IsAlgebraic (Polynomial ℚ) f
  linear_lam_litt_order_one_integrality :
    ∀ (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N),
    IsAlgebraic (Polynomial ℚ) f
  linear_lam_litt_order_one_algebraic_ode_omega :
    ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)),
    IsAlgebraic (Polynomial ℚ) f
  linear_lam_litt_order_one_algebraic_ode_integrality :
    ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N),
    IsAlgebraic (Polynomial ℚ) f
  rational_linear_ode_algebraic_of_mod_p_solutions :
    ∀ (r : ℕ) (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (D : ℕ) (hD : 0 < D) (aZ : ℕ → ℤ[X])
    (hclear : ∀ i ≤ r, (aZ i).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * a i)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin r, ∑ i ∈ Finset.range (r + 1),
        (aZ i).map (Int.castRingHom (ZMod p)) * Polynomial.derivative^[i] (y j) = 0),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  fuchsian_euler_algebraic :
    ∀ (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((fuchsianEulerCoeff b c r a i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  hypergeometric_algebraic_of_mod_p_truncations :
    ∀ (D : ℕ) (hD : 0 < D) (A B C : ℤ)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  gauss_hypergeometric_interlacing_algebraic :
    ∀ (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  schwarz_dihedral_algebraic :
    ∀ (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hnd : ¬ ((b : ℤ) ∣ 2 * a)),
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2 * b) (2 * a) (-(2 * a)) b i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  schwarz_tetrahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 5 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  schwarz_octahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 24 (-1) 7 12 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y
  schwarz_icosahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 60 (-1) 11 30 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y

theorem family_of_upstream (gk : _root_.PCurvatureTheory.Grothendieck) :
    AlgebraicityFamily := by
  have hGK := matchSystem.mpr gk
  have hSF : PCurvatureTheory.ScalarForm :=
    _root_.PCurvatureLinearODE.Transfer.scalar_of_upstream gk
  exact {
    linear_lam_litt_full_rank_system_omega := @linear_lam_litt_full_rank_system_omega hGK
    linear_lam_litt_full_rank_scalar_omega := @linear_lam_litt_full_rank_scalar_omega hGK
    linear_lam_litt_order_one_omega := @linear_lam_litt_order_one_omega hGK
    linear_lam_litt_order_one_integrality := @linear_lam_litt_order_one_integrality hGK
    linear_lam_litt_order_one_algebraic_ode_omega := @linear_lam_litt_order_one_algebraic_ode_omega hGK
    linear_lam_litt_order_one_algebraic_ode_integrality := @linear_lam_litt_order_one_algebraic_ode_integrality hGK
    rational_linear_ode_algebraic_of_mod_p_solutions := @rational_linear_ode_algebraic_of_mod_p_solutions hSF
    fuchsian_euler_algebraic := @fuchsian_euler_algebraic hSF
    hypergeometric_algebraic_of_mod_p_truncations := @hypergeometric_algebraic_of_mod_p_truncations hSF
    gauss_hypergeometric_interlacing_algebraic := @gauss_hypergeometric_interlacing_algebraic hSF
    schwarz_dihedral_algebraic := @schwarz_dihedral_algebraic hSF
    schwarz_tetrahedral_algebraic := @schwarz_tetrahedral_algebraic hSF
    schwarz_octahedral_algebraic := @schwarz_octahedral_algebraic hSF
    schwarz_icosahedral_algebraic := @schwarz_icosahedral_algebraic hSF
  }

end D02Audit.PCurvatureLinearODE

#print axioms D02Audit.PCurvatureLinearODE.matchSystem
#print axioms D02Audit.PCurvatureLinearODE.family_of_upstream
