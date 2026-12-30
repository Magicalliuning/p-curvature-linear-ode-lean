/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Predicates from The Formal Conjectures Authors. The proof uses the
integral criterion of constantterm/gln and the arithmetic input credited
to Cameron-Lyons in NOTICE.
-/
module

import compatibility.ConstantRelations
import compatibility.Localize
import compatibility.Primitive

/-!
Exact reduction of both linear Lam–Litt implications to the remaining
ordinary scalar equations. For the integral implication one can first
strip off every rightmost factor D. No such step is assumed for omega
integrality.
-/
namespace D02Ordinary
open PCurvatureLinearODE.Transfer PowerSeries
open scoped Polynomial

def Window (f : ℚ⟦X⟧) : Prop :=
  ∃ ω, omegaSuperlinear ω ∧ omegaIntegral ω (coeff · f)

def Localized (f : ℚ⟦X⟧) : Prop :=
  ∃ N, IsCoeffIntegralAdjointInvNat f N

def LinearClaim (P T : ℚ⟦X⟧ → Prop) : Prop :=
  ∀ (n : ℕ) (f : ℚ⟦X⟧) (g : MvRatFunc (Fin (n+1)) ℚ),
    IsSolutionOfAlgebraicODE n f g → IsLinearHomogeneousRHS n g → P f → T f

def HasAuxiliaries (n : ℕ) (a : ℕ → ℚ[X]) (f : ℚ⟦X⟧) : Prop :=
  ∃ (F : Fin n → ℚ⟦X⟧) (j : Fin n), F j = f ∧ (∀ k, OrdinarySolution n a (F k)) ∧
    FreeExcept F j ∧ ∀ k, k ≠ j → IsAlgebraic ℚ[X] (F k)

def Remaining (n : ℕ) (a : ℕ → ℚ[X]) (f : ℚ⟦X⟧) : Prop :=
  2 ≤ n ∧ f ≠ 0 ∧ ¬ HasAuxiliaries n a f ∧
    (n = 2 → ∀ u, OrdinarySolution n a u → IsAlgebraic ℚ[X] u → u = 0)

theorem remaining_or_algebraic {n : ℕ} {a : ℕ → ℚ[X]} {f : ℚ⟦X⟧}
    (h : OrdinarySolution n a f) (hw : Window f) :
    Remaining n a f ∨ IsAlgebraic ℚ[X] f := by
  obtain ⟨ω,hw⟩ := hw
  by_cases hf : f = 0
  · exact Or.inr (hf.symm ▸ isAlgebraic_zero)
  have hne : a n ≠ 0 := fun e => h.1 (by rw [e,Polynomial.coeff_zero])
  by_cases h0 : n = 0
  · subst n
    have he := h.2
    have hn : (a 0 : ℚ⟦X⟧) ≠ 0 := fun e => hne (Polynomial.coe_eq_zero_iff.mp e)
    exact (mul_ne_zero hn hf (by simpa using he)).elim
  by_cases h1 : n = 1
  · subst n
    exact Or.inr (rank_one_omega a f ⟨hne,h.2⟩ ω hw)
  by_cases hc : HasAuxiliaries n a f
  · obtain ⟨F,j,rfl,hs,hi,hk⟩ := hc
    exact Or.inr (single_with_auxiliaries hs j hi hk ω hw)
  by_cases ha : IsAlgebraic ℚ[X] f
  · exact Or.inr ha
  refine Or.inl ⟨by omega,hf,hc,?_⟩
  rintro rfl u hu halg
  exact by_contra fun hne' => ha (second_order h hu hne' halg ω hw)

theorem window_iff :
    LinearClaim Window Localized ↔
    ∀ n a f, OrdinarySolution n a f → Remaining n a f → Window f → Localized f := by
  constructor
  · exact fun h n a f he _ => h n f _ he.rhs he.linear
  intro h n f g he hl hw
  obtain ⟨a,ha⟩ := linear_rhs_iff_ordinary.mp ⟨g,he,hl⟩
  exact (remaining_or_algebraic ha hw).elim (fun hr => h n a f ha hr hw) localized_of_algebraic

theorem derivative_solution {n : ℕ} {a : ℕ → ℚ[X]} {f : ℚ⟦X⟧}
    (he : OrdinarySolution (n+1) a f) (h0 : a 0 = 0) :
    OrdinarySolution n (fun i => a (i+1)) (derivative f) := by
  refine ⟨he.1,?_⟩
  have h := he.2
  rw [Finset.sum_range_succ',h0,Polynomial.coe_zero,zero_mul,add_zero] at h
  simpa only [Function.iterate_succ_apply] using h

theorem integral_iff :
    LinearClaim Localized (IsAlgebraic ℚ[X]) ↔
    ∀ n a f, OrdinarySolution n a f → a 0 ≠ 0 → Remaining n a f →
      Localized f → IsAlgebraic ℚ[X] f := by
  constructor
  · exact fun h n a f he _ _ => h n f _ he.rhs he.linear
  intro h n f g he hl hN
  obtain ⟨a,ha⟩ := linear_rhs_iff_ordinary.mp ⟨g,he,hl⟩
  clear he hl g
  induction n generalizing a f with
  | zero =>
    obtain ⟨N,hN⟩ := hN
    exact (remaining_or_algebraic ha (integrality_implies_omega_integrality f N hN)).resolve_left
      (fun hr => by have := hr.1; omega)
  | succ n ih =>
    obtain ⟨N,hN⟩ := hN
    by_cases h0 : a 0 = 0
    · exact D02Primitive.primitive_algebraic f
        ⟨ℤAdjoinInvNat N,Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton _,rfl⟩,hN⟩
        (ih _ ⟨N,localized_derivative hN⟩ _ (derivative_solution ha h0))
    exact (remaining_or_algebraic ha (integrality_implies_omega_integrality f N hN)).elim
      (fun hr => h _ _ _ ha h0 hr ⟨N,hN⟩) id

end D02Ordinary
#print axioms D02Ordinary.remaining_or_algebraic
#print axioms D02Ordinary.window_iff
#print axioms D02Ordinary.integral_iff
