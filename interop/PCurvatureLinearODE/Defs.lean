module

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Shared Pure-Mathlib Definitions for $p$-Curvature Linear ODE Algebraicity and Linear Lam–Litt

All definitions in this file use 100% native Mathlib types:
- `namespace PCurvatureTheory` reproduces `higher`, `ZeroCurvature`, `Grothendieck`, and
  `ScalarForm` verbatim from `constantterm/gln` (`Challenge.lean` L35720–35790,
  `PCurvature/Statement.lean`, `PCurvature/EquivalentForms/Variants.lean`, commit `9924a353b`).
- `namespace LamLitt` reproduces `IsSolutionOfAlgebraicODE`, `ℤAdjoinInvNat`,
  `IsCoeffIntegralAdjointInvNat`, `omegaIntegral`, and `omegaSuperlinear` verbatim from
  `google-deepmind/formal-conjectures` (`FormalConjectures/LittProblems/1.lean`).
-/

open Polynomial PowerSeries MvPolynomial

/-- The field of multivariate rational functions in variables indexed by `σ` over a commutative
ring `K`, matching `FormalConjecturesForMathlib.FieldTheory.MvRatFunc.Defs`. -/
abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

namespace PCurvatureTheory

open Polynomial NumberField
open scoped PowerSeries

section Curvature
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Higher derivative matrices `H_n` satisfying `q^n Y^{(n)} = H_n Y` for any solution of
`q Y' = A Y`. Matches `constantterm/gln` `PCurvature/Statement/Curvature.lean` verbatim. -/
noncomputable def higher (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 =>
      q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n +
        higher q A n * A

/-- Vanishing of the `p`-curvature modulo `p`: every entry coefficient of `higher q A p` is
divisible by `p`. Matches `constantterm/gln` `PCurvature/Statement/Curvature.lean` verbatim. -/
def ZeroCurvature (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

end Curvature

/-- The Grothendieck–Katz $p$-curvature theorem for linear differential systems over number
fields, matching `constantterm/gln` `PCurvature/Statement.lean` (`Challenge.lean` L35733) verbatim. -/
def Grothendieck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)

/-- The scalar mod-`p` polynomial-solution form of the Grothendieck–Katz $p$-curvature theorem,
matching `constantterm/gln` `PCurvature/EquivalentForms/Variants.lean` (`Challenge.lean` L35784)
verbatim. -/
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

/--
A power series $f$ is a solution of an algebraic ODE defined by the rational function
$g \in \mathbb{Q}(z, y_0, \dots, y_{n-1})$ if $f^{(n)}(z) = g(z, f(z), f'(z), \dots, f^{(n-1)}(z))$
and $g(0, f(0), f'(0), \dots, f^{(n-1)}(0))$ is defined.
Matches `FormalConjectures/LittProblems/1.lean` verbatim.
-/
def IsSolutionOfAlgebraicODE (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  let pt : Fin (n + 1) → PowerSeries ℚ :=
    Fin.cases PowerSeries.X (fun i : Fin n ↦ PowerSeries.derivative^[i.val] f)
  ∃ p q : MvPolynomial (Fin (n + 1)) ℚ,
    g = (algebraMap _ _ p) / (algebraMap _ _ q) ∧
    q.eval (PowerSeries.constantCoeff ∘ pt) ≠ 0 ∧
    PowerSeries.derivative^[n] f * MvPolynomial.aeval pt q = MvPolynomial.aeval pt p

def ℤAdjoinInvNat (N : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(1 / N : ℚ)}

/--
There exists $N$ such that for all $n$, the $n$-th coefficient of $f$ is in $\mathbb{Z}[1/N]$.
Matches `FormalConjectures/LittProblems/1.lean` verbatim.
-/
def IsCoeffIntegralAdjointInvNat (f : PowerSeries ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n f ∈ ℤAdjoinInvNat N

/--
For an integer-valued function $\omega$ on the set of primes and a sequence $a_n$ of rational
numbers, $\omega$-integrality means that for each prime $p$, $a_0, \dots, a_{\omega(p)} \in \mathbb{Z}_{(p)}$.
Matches `FormalConjectures/LittProblems/1.lean` verbatim.
-/
def omegaIntegral (ω : Nat.Primes → ℤ) (a : ℕ → ℚ) : Prop :=
  ∀ p : Nat.Primes, ∀ j : ℕ, (j : ℤ) ≤ ω p → Nat.Coprime (a j).den p

/--
The growth condition $\lim_{p \to \infty} \omega(p) / p = \infty$.
Matches `FormalConjectures/LittProblems/1.lean` verbatim.
-/
def omegaSuperlinear (ω : Nat.Primes → ℤ) : Prop :=
  Filter.Tendsto (fun p : Nat.Primes ↦ (ω p : ℝ) / p)
    (Filter.comap (fun p : Nat.Primes ↦ (p : ℕ)) Filter.atTop) Filter.atTop

/-- Embedding $\mathbb{Q}[z] \hookrightarrow \mathbb{Q}[z, y_0, \dots, y_{n-1}]$ sending $z$ to
variable `0 : Fin (n + 1)`. -/
noncomputable def polyToMv (n : ℕ) : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))

/-- A rational function $g \in \mathbb{Q}(z, y_0, \dots, y_{n-1})$ is homogeneous linear in
$(y_0, \dots, y_{n-1})$ if $g = (\sum_{i=0}^{n-1} b_i(z) y_i) / q(z)$ with $q, b_i \in \mathbb{Q}[z]$
and $q \neq 0$. -/
def IsLinearHomogeneousRHS (n : ℕ) (g : MvRatFunc (Fin (n + 1)) ℚ) : Prop :=
  ∃ (q : Polynomial ℚ) (b : Fin n → Polynomial ℚ), q ≠ 0 ∧
    g = algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (∑ i : Fin n, polyToMv n (b i) * MvPolynomial.X i.succ) /
        algebraMap (MvPolynomial (Fin (n + 1)) ℚ) (MvRatFunc (Fin (n + 1)) ℚ)
          (polyToMv n q)

/-- A formal power series $f \in \mathbb{Q}[[z]]$ solves an order-$r$ homogeneous linear ODE
with polynomial coefficients $a : \mathbb{N} \to \mathbb{Q}[z]$ and $a_r \neq 0$. -/
def IsSolutionOfLinearODE (r : ℕ) (a : ℕ → Polynomial ℚ) (f : PowerSeries ℚ) : Prop :=
  a r ≠ 0 ∧
    ∑ i ∈ Finset.range (r + 1), (a i : PowerSeries ℚ) * PowerSeries.derivative^[i] f = 0

end LamLitt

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

/-- One composition step `y ↦ b (X - c) y' - a y` on polynomial-coefficient linear ODEs. -/
noncomputable def eulerStep (b c a : ℤ) (coeffs : ℕ → Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C b * (Polynomial.X - Polynomial.C c) * Polynomial.derivative (coeffs 0) -
      Polynomial.C a * coeffs 0
  | i + 1 =>
      Polynomial.C b * (Polynomial.X - Polynomial.C c) *
        (Polynomial.derivative (coeffs (i + 1)) + coeffs i) -
      Polynomial.C a * coeffs (i + 1)

/-- Explicit polynomial coefficients of the iterated $r$-th order Fuchsian Euler operator
$\prod_{k=0}^{r-1} \bigl(b (X - c) \frac{d}{dX} - a_k\bigr)$ acting on $y \mapsto \sum_{i=0}^r c_i y^{(i)}$. -/
noncomputable def fuchsianEulerCoeff (b c : ℤ) :
    (r : ℕ) → (Fin r → ℤ) → ℕ → Polynomial ℤ
  | 0, _ => fun i => if i = 0 then 1 else 0
  | r + 1, a => eulerStep b c (a 0) (fuchsianEulerCoeff b c r (fun j => a j.succ))

end PCurvatureLinearODE
