/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Definitions restated from constantterm/gln 9924a353b78b and
Copyright 2026 The Formal Conjectures Authors, FormalConjectures/LittProblems/1.lean.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# Challenge Statements: p-Curvature Linear ODE Algebraicity, Linear Lam–Litt,
# and Beukers–Heckman / Schwarz Hypergeometric Algebraicity

100% pure Mathlib (`v4.34.1`) challenge file declaring:
- All **17** archived D02 targets in `D02Audit.PCurvatureLinearODE` (3 unconditional
  mod-`p` / `p`-curvature core bridges + 14 algebraicity theorems from verbatim
  `PCurvatureTheory.Grothendieck` / `ScalarForm`);
- All **12** additional unconditional characteristic-zero algebraicity theorems in
  `D02Audit.Unconditional` proved WITHOUT `Grothendieck`, `ScalarForm`, or `GaussianModel`
  (covering 14/17 of the archived challenge unconditionally plus the genuine tetrahedral
  `(1/2, 1/3, 1/3)` family `schwarz_tetrahedral_233` and `half_difference_algebraic`).
-/

noncomputable section

namespace D02Audit
open Polynomial PowerSeries MvPolynomial Matrix
open scoped PowerSeries

abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

namespace PCurvatureTheory

open Polynomial NumberField
open scoped PowerSeries

section Curvature
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

noncomputable def higher (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 =>
      q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n +
        higher q A n * A

def ZeroCurvature (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

end Curvature

def Grothendieck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)

def ScalarForm : Prop :=
  ∀ (r : ℕ) (a : ℕ → ℤ[X]), a r ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => Polynomial.derivative^[i] (y j)).det ≠ 0) ∧
      ∀ j, ∑ i ∈ .range (r + 1), (a i).map (Int.castRingHom (ZMod p)) * Polynomial.derivative^[i] (y j) = 0) →
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ .range (r + 1), (taylor s ((a i).map (Int.castRingHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0 → IsAlgebraic L[X] y

end PCurvatureTheory

namespace LamLitt

def IsSolutionOfAlgebraicODE (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  let pt : Fin (n + 1) → PowerSeries ℚ :=
    Fin.cases PowerSeries.X (fun i : Fin n ↦ PowerSeries.derivative^[i.val] f)
  ∃ p q : MvPolynomial (Fin (n + 1)) ℚ,
    g = (algebraMap _ _ p) / (algebraMap _ _ q) ∧
    q.eval (PowerSeries.constantCoeff ∘ pt) ≠ 0 ∧
    PowerSeries.derivative^[n] f * MvPolynomial.aeval pt q = MvPolynomial.aeval pt p

def ℤAdjoinInvNat (N : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(1 / N : ℚ)}

def IsCoeffIntegralAdjointInvNat (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n f ∈ ℤAdjoinInvNat N

def omegaIntegral (ω : Nat.Primes → ℤ) (a : ℕ → ℚ) : Prop :=
  ∀ p : Nat.Primes, ∀ j : ℕ, (j : ℤ) ≤ ω p → Nat.Coprime (a j).den p

def omegaSuperlinear (ω : Nat.Primes → ℤ) : Prop :=
  Filter.Tendsto (fun p : Nat.Primes ↦ (ω p : ℝ) / p)
    (Filter.comap (fun p : Nat.Primes ↦ (p : ℕ)) Filter.atTop) Filter.atTop

noncomputable def polyToMv (n : ℕ) : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))

def IsLinearHomogeneousRHS (n : ℕ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  ∃ (q : Polynomial ℚ) (b : Fin n → Polynomial ℚ), q ≠ 0 ∧
    g = algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (∑ i : Fin n, polyToMv n (b i) * MvPolynomial.X i.succ) /
        algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (polyToMv n q)

def IsSolutionOfLinearODE (r : ℕ) (a : ℕ → Polynomial ℚ) (f : PowerSeries ℚ) : Prop :=
  a r ≠ 0 ∧
    ∑ i ∈ Finset.range (r + 1), (a i : PowerSeries ℚ) * PowerSeries.derivative^[i] f = 0

end LamLitt

namespace PCurvatureLinearODE

noncomputable def hypergeomCoeff (D : ℕ) (A B C : ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C (-A * B)
  | 1 => Polynomial.C (D : ℤ) * (Polynomial.C C - Polynomial.C (A + B + D) * Polynomial.X)
  | 2 => Polynomial.C ((D : ℤ) ^ 2) * (Polynomial.X * (1 - Polynomial.X))
  | _ => 0

def HypergeomInterlaces (D : ℕ) (A B C : ℤ) : Prop :=
  2 ≤ D ∧ ¬ ((D : ℤ) ∣ A) ∧ ¬ ((D : ℤ) ∣ B) ∧ ¬ ((D : ℤ) ∣ C) ∧
  ∀ k : ℕ, Nat.Coprime k D →
    min ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ)) < (k * C) % (D : ℤ) ∧
    (k * C) % (D : ℤ) < max ((k * A) % (D : ℤ)) ((k * B) % (D : ℤ))

noncomputable def eulerStep (b c a : ℤ) (coeffs : ℕ → Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C b * (Polynomial.X - Polynomial.C c) * Polynomial.derivative (coeffs 0) -
      Polynomial.C a * coeffs 0
  | i + 1 =>
      Polynomial.C b * (Polynomial.X - Polynomial.C c) *
        (Polynomial.derivative (coeffs (i + 1)) + coeffs i) -
      Polynomial.C a * coeffs (i + 1)

noncomputable def fuchsianEulerCoeff (b c : ℤ) :
    (r : ℕ) → (Fin r → ℤ) → ℕ → Polynomial ℤ
  | 0, _ => fun i => if i = 0 then 1 else 0
  | r + 1, a => eulerStep b c (a 0) (fuchsianEulerCoeff b c r (fun j => a j.succ))

/-! ### Part I: All 17 Archived D02 Targets -/

theorem zeroCurvature_of_omegaIntegral_system {r : ℕ}
    (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (Y : Matrix (Fin r) (Fin r) (PowerSeries ℚ))
    (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, (q.map (Int.castRingHom ℚ) : PowerSeries ℚ) * PowerSeries.derivative (Y i j) =
      ∑ l, ((A i l).map (Int.castRingHom ℚ) : PowerSeries ℚ) * Y l j)
    (ω : Nat.Primes → ℤ) (hω_sup : LamLitt.omegaSuperlinear ω)
    (hω_int : ∀ i j, LamLitt.omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime →
      PCurvatureTheory.ZeroCurvature
        (q.map (Int.castRingHom (NumberField.RingOfIntegers ℚ)))
        (A.map (Polynomial.map (Int.castRingHom (NumberField.RingOfIntegers ℚ)))) p := sorry

theorem hypergeom_mod_p_basis_of_interlacing
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0 := sorry

theorem fuchsian_euler_mod_p_basis (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (Matrix.of fun i j : Fin r => Polynomial.derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin r, ∑ i ∈ Finset.range (r + 1),
        (fuchsianEulerCoeff b c r a i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0 := sorry

theorem linear_lam_litt_full_rank_system_omega
    (hGK : PCurvatureTheory.Grothendieck) {r : ℕ}
    (q : ℚ[X]) (hq : q ≠ 0) (A : Matrix (Fin r) (Fin r) ℚ[X])
    (Y : Matrix (Fin r) (Fin r) (PowerSeries ℚ)) (hdet : Y.det ≠ 0)
    (hsol : ∀ i j, (q : PowerSeries ℚ) * PowerSeries.derivative (Y i j) =
      ∑ l, (A i l : PowerSeries ℚ) * Y l j)
    (ω : Nat.Primes → ℤ) (hω_sup : LamLitt.omegaSuperlinear ω)
    (hω_int : ∀ i j, LamLitt.omegaIntegral ω (PowerSeries.coeff · (Y i j))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : Fin r → L⟦X⟧),
      (∀ i, (Polynomial.taylor s (q.map (Rat.castHom L)) : L⟦X⟧) *
          PowerSeries.derivative (R := L) (y i) =
        ∑ l, (Polynomial.taylor s ((A i l).map (Rat.castHom L)) : L⟦X⟧) * y l) →
      ∀ i, IsAlgebraic L[X] (y i) := sorry

theorem linear_lam_litt_full_rank_scalar_omega
    (hGK : PCurvatureTheory.Grothendieck) {r : ℕ}
    (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (f : Fin r → PowerSeries ℚ)
    (hsol : ∀ j : Fin r, LamLitt.IsSolutionOfLinearODE r a (f j))
    (hwronsk : (Matrix.of fun i j : Fin r => PowerSeries.derivative^[i.val] (f j)).det ≠ 0)
    (ω : Nat.Primes → ℤ) (hω_sup : LamLitt.omegaSuperlinear ω)
    (hω_int : ∀ j : Fin r, LamLitt.omegaIntegral ω (PowerSeries.coeff · (f j))) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L⟦X⟧) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem linear_lam_litt_order_one_omega
    (hGK : PCurvatureTheory.Grothendieck)
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_integrality
    (hGK : PCurvatureTheory.Grothendieck)
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_algebraic_ode_omega
    (hGK : PCurvatureTheory.Grothendieck)
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_algebraic_ode_integrality
    (hGK : PCurvatureTheory.Grothendieck)
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem rational_linear_ode_algebraic_of_mod_p_solutions
    (hSF : PCurvatureTheory.ScalarForm)
    (r : ℕ) (a : ℕ → ℚ[X]) (ha : a r ≠ 0)
    (D : ℕ) (hD : 0 < D) (aZ : ℕ → ℤ[X])
    (hclear : ∀ i ≤ r, (aZ i).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * a i)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin r, ∑ i ∈ Finset.range (r + 1),
        (aZ i).map (Int.castRingHom (ZMod p)) * Polynomial.derivative^[i] (y j) = 0) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((a i).map (Rat.castHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem fuchsian_euler_algebraic (hSF : PCurvatureTheory.ScalarForm)
    (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((fuchsianEulerCoeff b c r a i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem hypergeometric_algebraic_of_mod_p_truncations
    (hSF : PCurvatureTheory.ScalarForm)
    (D : ℕ) (hD : 0 < D) (A B C : ℤ)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem gauss_hypergeometric_interlacing_algebraic
    (hSF : PCurvatureTheory.ScalarForm)
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_dihedral_algebraic
    (hSF : PCurvatureTheory.ScalarForm)
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hnd : ¬ ((b : ℤ) ∣ 2 * a)) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2 * b) (2 * a) (-(2 * a)) b i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_tetrahedral_algebraic (hSF : PCurvatureTheory.ScalarForm) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 5 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_octahedral_algebraic (hSF : PCurvatureTheory.ScalarForm) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 24 (-1) 7 12 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_icosahedral_algebraic (hSF : PCurvatureTheory.ScalarForm) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 60 (-1) 11 30 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

end PCurvatureLinearODE

/-! ### Part II: Unconditional Algebraicity Theorems (NO `Grothendieck`, NO `ScalarForm`, NO `GaussianModel`) -/

namespace Unconditional
open PCurvatureLinearODE

theorem linear_lam_litt_order_one_omega
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_integrality
    (a : ℕ → ℚ[X]) (f : PowerSeries ℚ) (hODE : LamLitt.IsSolutionOfLinearODE 1 a f)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_algebraic_ode_omega
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (ω : Nat.Primes → ℤ) (hω : LamLitt.omegaSuperlinear ω ∧ LamLitt.omegaIntegral ω (PowerSeries.coeff · f)) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem linear_lam_litt_order_one_algebraic_ode_integrality
    (f : PowerSeries ℚ) (g : MvRatFunc (Fin 2) ℚ)
    (hODE : LamLitt.IsSolutionOfAlgebraicODE 1 f g)
    (hlin : LamLitt.IsLinearHomogeneousRHS 1 g)
    (N : ℕ) (hN : LamLitt.IsCoeffIntegralAdjointInvNat f N) :
    IsAlgebraic (Polynomial ℚ) f := sorry

theorem fuchsian_euler_algebraic
    (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((fuchsianEulerCoeff b c r a i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem hypergeometric_algebraic_of_mod_p_truncations
    (D : ℕ) (hD : 0 < D) (A B C : ℤ)
    (hmod : ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin 2 → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(Polynomial.X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin 2 => Polynomial.derivative^[i.val] (y j)).det ≠ 0) ∧
      ∀ j : Fin 2, ∑ i ∈ Finset.range 3,
        (hypergeomCoeff D A B C i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem gauss_hypergeometric_interlacing_algebraic
    (D : ℕ) (A B C : ℤ) (hI : HypergeomInterlaces D A B C) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff D A B C i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_dihedral_algebraic
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hnd : ¬ ((b : ℤ) ∣ 2 * a)) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2 * b) (2 * a) (-(2 * a)) b i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_tetrahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 5 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_tetrahedral_233 :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 3 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_octahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 24 (-1) 7 12 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

theorem schwarz_icosahedral_algebraic :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 60 (-1) 11 30 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := sorry

end Unconditional
end D02Audit
