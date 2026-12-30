/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.FiniteTests
import PCurvatureLinearODE.GaussScalar
import Mathlib.RingTheory.Coprime.Lemmas

/-! The dihedral family and three individual Schwarz parameter triples. -/
open Polynomial
open scoped PowerSeries
namespace PCurvatureLinearODE

theorem dihedral_interlaces (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hn : ¬ (b : ℤ) ∣ 2*a) :
    HypergeomInterlaces (2*b) (2*a) (-(2*a)) b := by
  have hb' : (0 : ℤ) < b := by omega
  have hn' : ¬ 2*(b : ℤ) ∣ 2*a := fun h => hn ((dvd_mul_left _ _).trans h)
  unfold HypergeomInterlaces
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by omega, hn', by simpa using hn', ?_, ?_⟩
  · rw [Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt hb'.le (by omega)]
    omega
  intro k hk
  have hodd : k % 2 = 1 := by
    have h2 := hk.coprime_dvd_right (dvd_mul_right 2 b)
    have hn2 : ¬ 2 ∣ k := Nat.prime_two.coprime_iff_not_dvd.mp h2.symm
    omega
  have hmid : ((k : ℤ)*b) % (2*b) = b := by
    have he : (k : ℤ)*b = (b : ℤ) + (2*b)*(k/2 : ℕ) := by
      conv_lhs => rw [show (k : ℤ) = 2*((k/2 : ℕ) : ℤ)+1 by omega]
      ring
    rw [he, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  let z := (k : ℤ) * (2*a)
  have hnb : ¬ (b : ℤ) ∣ z := by
    have hk' := hk.coprime_dvd_right (dvd_mul_left b 2)
    have hcop := Nat.isCoprime_iff_coprime.mpr hk'
    exact fun h => hn (hcop.symm.dvd_of_dvd_mul_left h)
  have hnd : ¬ 2*(b : ℤ) ∣ z := fun h => hnb ((dvd_mul_left _ _).trans h)
  have hne : z % (2*b) ≠ (b : ℤ) := by
    intro he
    apply hnb
    have heq := Int.emod_add_mul_ediv z (2*b)
    rw [he] at heq
    exact ⟨1 + 2*(z/(2*b)), heq.symm.trans (by ring)⟩
  rw [hmid, mul_neg]
  change min (z % (2*b)) (-z % (2*b)) < (b : ℤ) ∧
    (b : ℤ) < max (z % (2*b)) (-z % (2*b))
  rw [Int.neg_emod, ite_eq_right hnd]
  omega

theorem schwarz_dihedral_algebraic
    (hSF : ScalarCriterion)
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hnd : ¬ ((b : ℤ) ∣ 2 * a)) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff (2 * b) (2 * a) (-(2 * a)) b i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  gauss_hypergeometric_interlacing_algebraic hSF (2*b) (2*a) (-(2*a)) b (dihedral_interlaces a b hb hnd)

theorem schwarz_tetrahedral_algebraic (hSF : ScalarCriterion) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 12 (-1) 5 6 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  gauss_hypergeometric_interlacing_algebraic hSF 12 (-1) 5 6 tetrahedral

theorem schwarz_octahedral_algebraic (hSF : ScalarCriterion) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 24 (-1) 7 12 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  gauss_hypergeometric_interlacing_algebraic hSF 24 (-1) 7 12 octahedral

theorem schwarz_icosahedral_algebraic (hSF : ScalarCriterion) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range 3,
        (Polynomial.taylor s ((hypergeomCoeff 60 (-1) 11 30 i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y :=
  gauss_hypergeometric_interlacing_algebraic hSF 60 (-1) 11 30 icosahedral

end PCurvatureLinearODE
#print axioms PCurvatureLinearODE.dihedral_interlaces
#print axioms PCurvatureLinearODE.schwarz_dihedral_algebraic
#print axioms PCurvatureLinearODE.schwarz_tetrahedral_algebraic
#print axioms PCurvatureLinearODE.schwarz_octahedral_algebraic
#print axioms PCurvatureLinearODE.schwarz_icosahedral_algebraic
