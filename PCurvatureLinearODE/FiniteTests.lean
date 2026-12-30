/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Interlacing

/-! A finite test for the residue condition. -/
namespace PCurvatureLinearODE

theorem finite_test (D : ℕ) (A B C : ℤ) (hD : 2 ≤ D)
    (hA : ¬ ((D : ℤ) ∣ A)) (hB : ¬ ((D : ℤ) ∣ B)) (hC : ¬ ((D : ℤ) ∣ C))
    (hf : ∀ r : Fin D, Nat.Coprime r.val D →
      min ((r.val * A) % (D : ℤ)) ((r.val * B) % (D : ℤ)) < (r.val * C) % (D : ℤ) ∧
      (r.val * C) % (D : ℤ) < max ((r.val * A) % (D : ℤ)) ((r.val * B) % (D : ℤ))) :
    HypergeomInterlaces D A B C := by
  refine ⟨hD, hA, hB, hC, fun k hk => ?_⟩
  have hcop : Nat.Coprime (k % D) D := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hk.gcd_eq_one
  have e (x : ℤ) : ((k : ℤ) * x) % D = (((k % D : ℕ) : ℤ) * x) % D := by
    rw [Int.natCast_emod, Int.mul_emod, Int.mul_emod ((k : ℤ) % D) x (D : ℤ), Int.emod_emod]
  rw [e A, e B, e C]
  exact hf ⟨k % D, Nat.mod_lt _ (by omega)⟩ hcop

theorem tetrahedral : HypergeomInterlaces 12 (-1) 5 6 :=
  finite_test _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem octahedral : HypergeomInterlaces 24 (-1) 7 12 :=
  finite_test _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem icosahedral : HypergeomInterlaces 60 (-1) 11 30 :=
  finite_test _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.finite_test
#print axioms PCurvatureLinearODE.tetrahedral
#print axioms PCurvatureLinearODE.octahedral
#print axioms PCurvatureLinearODE.icosahedral
