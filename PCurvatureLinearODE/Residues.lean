/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic

/-!
Transport of strict residue order from a denominator D to a larger
coprime modulus p. Primality is not used. Each numerator is lifted
separately, so the comparison applies to longer lists as well.
-/
namespace PCurvatureLinearODE
namespace Residues

/-- The representative of -X/D mod p is obtained by first multiplying
X by the inverse of p mod D, then subtracting X and dividing by D
after scaling that residue by p. -/
theorem lift {D p k : ℕ} (hd : 0 < D) (hk : (k : ZMod D) * (p : ZMod D) = 1)
    (X : ℤ) (hn : ¬ (D : ℤ) ∣ X) (hx : X.natAbs < p) :
    ∃ n : ℕ, n < p ∧ (D : ℤ) * n = ((k : ℤ) * X % D) * p - X ∧
      (D : ZMod p) * (n : ZMod p) + (X : ZMod p) = 0 := by
  let t := (k : ℤ) * X % D
  have htd : t < D := Int.emod_lt_of_pos _ (by omega)
  have he : (t : ZMod D) * p = X := by
    rw [show (t : ZMod D) = (k : ZMod D) * X by
      unfold t; rw [ZMod.intCast_mod, Int.cast_mul, Int.cast_natCast],
      mul_right_comm, hk, one_mul]
  have ht : 1 ≤ t := by
    have ht0 : 0 ≤ t := Int.emod_nonneg _ (by omega)
    by_contra h
    rw [show t = 0 from by omega, Int.cast_zero, zero_mul] at he
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd X D).mp he.symm)
  have dv : (D : ℤ) ∣ t * p - X := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      he, sub_self]
  obtain ⟨q, hq⟩ := dv
  have lo : (0 : ℤ) < D * q := by
    have hb := mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg p)
    rw [one_mul] at hb
    omega
  have hi : (D : ℤ) * q < (D : ℤ) * p := by
    have hb := mul_le_mul_of_nonneg_right (show t + 1 ≤ (D : ℤ) by omega) (Int.natCast_nonneg p)
    rw [add_mul, one_mul] at hb
    omega
  have hq0 : 0 < q := pos_of_mul_pos_right lo (Int.natCast_nonneg D)
  have hqp : q < p := lt_of_mul_lt_mul_left hi (Int.natCast_nonneg D)
  refine ⟨q.toNat, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hq0.le]; exact hq.symm
  · have eq : (D : ℤ) * (q.toNat : ℤ) + X = t * p := by
      rw [Int.toNat_of_nonneg hq0.le, ← hq, sub_add_cancel]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero] using congrArg (Int.cast : ℤ → ZMod p) eq

theorem compare {D p i j : ℕ} {x y s t : ℤ}
    (hi : (D : ℤ) * i = s * p - x) (hj : (D : ℤ) * j = t * p - y)
    (hxy : x.natAbs + y.natAbs < p) (hst : s < t) : i < j := by
  have hb := mul_le_mul_of_nonneg_right (show s + 1 ≤ t by omega) (Int.natCast_nonneg p)
  rw [add_mul, one_mul] at hb
  have h : (D : ℤ) * i < (D : ℤ) * j := by omega
  exact_mod_cast lt_of_mul_lt_mul_left h (Int.natCast_nonneg D)

theorem inverse {D p : ℕ} (hp : p.Coprime D) :
    ∃ k : ℕ, k.Coprime D ∧ (k : ZMod D) * p = 1 := by
  let u := ZMod.unitOfCoprime p hp
  refine ⟨_, ZMod.val_coe_unit_coprime u⁻¹, ?_⟩
  -- The unit inverse is definitionally the ZMod inverse.
  exact ZMod.val_inv_mul hp

end Residues
end PCurvatureLinearODE

#print axioms PCurvatureLinearODE.Residues.lift
#print axioms PCurvatureLinearODE.Residues.compare
#print axioms PCurvatureLinearODE.Residues.inverse
