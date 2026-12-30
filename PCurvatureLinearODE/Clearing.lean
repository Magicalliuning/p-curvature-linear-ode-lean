/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial
namespace PCurvatureLinearODE.Transfer

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem clear_family {ι : Type*} [Finite ι] (a : ι → ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ b : ι → ℤ[X], ∀ i,
      (b i).map (Int.castRingHom ℚ) = C (d : ℚ) * a i := by
  classical
  obtain ⟨⟨_,d,hd,rfl⟩,h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.map C (nonZeroDivisors ℤ)) a
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  have hh (i : ι) : ∃ b : ℤ[X], b.map (Int.castRingHom ℚ) = C (d : ℚ) * a i := by
    obtain ⟨b,hb⟩ := h i
    refine ⟨b, ?_⟩
    rw [Algebra.smul_def] at hb
    change b.map (Int.castRingHom ℚ) = (C d).map (Int.castRingHom ℚ) * a i at hb
    rw [Polynomial.map_C] at hb
    exact hb
  choose b hb using hh
  exact ⟨b,hb⟩

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.clear_family
