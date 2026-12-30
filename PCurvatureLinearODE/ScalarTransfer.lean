/-
Adapted from constantterm/gln (Apache-2.0), commit
9924a353b78b2920c20fdf585ae0e302d6206451,
PCurvature/ReductionToIrreducible/SolutionsModuloPrime.lean and
PCurvature/EquivalentForms/Variants.lean.
Local namespace and imports, with the integer curvature step separated.
-/
import PCurvatureLinearODE.System
import PCurvatureLinearODE.GaussScalar
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace PCurvatureLinearODE.Transfer
open Polynomial Matrix
open scoped PowerSeries

variable {R k ι : Type*} [CommRing R] [CommRing k] [IsDomain k] [Fintype ι] [DecidableEq ι] {p : ℕ} [CharP k p]

theorem higher_eq_zero (hp : 0 < p) (f : R →+* k) {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι ι k[X]} (hd : Y.det ≠ 0)
    (hY : q.map f • Y.map derivative = A.map (Polynomial.map f) * Y) (i j : ι) (n : ℕ) : f ((higher q A p i j).coeff n) = 0 := by
  have h : q.map f ^ p • Y.map derivative^[p] = higher (q.map f) (A.map (Polynomial.map f)) p * Y :=
    higher_solves (.id k[X]) derivative.toAddMonoidHom (derivative' (R := k)).leibniz (fun _ => rfl) hY p
  have h0 : Y.map derivative^[p] = 0 := Matrix.ext fun i j => by
    rw [map_apply, iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul, (CharP.cast_eq_zero_iff k[X] p _).2 (Nat.dvd_factorial hp le_rfl), zero_mul, Matrix.zero_apply]
  replace h := congrArg (· * Y.adjugate) h
  simp only [h0, smul_zero, zero_mul, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, higher_map] at h
  rw [← coeff_map, show (higher q A p i j).map f = 0 by simpa [hd] using congrFun₂ h i j, coeff_zero]

theorem wronskian_ne_zero (hp : 0 < p) {r : ℕ} {y : Fin r → k[X]} (hy : LinearIndependent (Algebra.adjoin k {(X : k[X]) ^ p}) y) :
    (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0 := by
  have (s : Finset (Fin r)) : ∀ c : Fin r → k[X], (∀ j ∉ s, c j = 0) → (∀ i < s.card, ∑ j, derivative^[i] (y j) * c j = 0) → ∀ j, c j = 0 := by
    induction s using Finset.strongInduction with | _ s ih
    refine fun c hs hc a => by_contra fun ha => ?_
    have has : a ∈ s := by_contra fun h => ha (hs a h)
    obtain ⟨d, hd⟩ : ∃ d : Fin r → k[X], ∀ j, d j = c j * c a ^ (p - 1) := ⟨_, fun _ => rfl⟩
    have hda : d a = c a ^ p := by rw [hd, mul_pow_sub_one hp.ne']
    have rel (i) (hi : i < s.card) : ∑ j, derivative^[i] (y j) * d j = 0 := by simp only [hd, ← mul_assoc, ← Finset.sum_mul, hc i hi, zero_mul]
    have const := ih (s.erase a) (Finset.erase_ssubset has) (fun j => derivative (d j)) (fun j hj => by
      by_cases h : j = a
      · simp [h, hda, derivative_pow]
      · rw [hd, hs j (by simpa [h] using hj), zero_mul, map_zero]) fun i hi => by
      rw [Finset.card_erase_of_mem has] at hi
      simpa only [map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib, ← Function.iterate_succ_apply', rel (i + 1) (by omega), zero_add, map_zero]
        using congrArg derivative (rel i (by omega))
    have mem (j) : d j ∈ Algebra.adjoin k {(X : k[X]) ^ p} := by
      rw [← expand_contract p (const j) hp.ne']
      exact aeval_mem_adjoin_singleton k _
    have := Fintype.linearIndependent_iff.1 hy (fun j => ⟨d j, mem j⟩)
      ((Finset.sum_congr rfl fun j _ => mul_comm (d j) (y j)).trans (rel 0 (Finset.card_pos.2 ⟨a, has⟩))) a
    exact pow_ne_zero p ha (hda ▸ congrArg Subtype.val this)
  intro h
  obtain ⟨c, h0, hc⟩ := exists_mulVec_eq_zero_iff.2 h
  exact h0 (funext (this .univ c (by simp) fun i hi => congrFun hc ⟨i, by simpa using hi⟩))

theorem scalar_modular_curvature {r : ℕ} (a : ℕ → ℤ[X]) (p : ℕ)
    (hp : Nat.Prime p) (z : Fin r → (ZMod p)[X])
    (hw : LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) z ∨
      (Matrix.of fun i j : Fin r => derivative^[i.val] (z j)).det ≠ 0)
    (hz : ∀ j, ∑ i ∈ Finset.range (r+1), (a i).map (Int.castRingHom (ZMod p)) *
        derivative^[i] (z j) = 0) :
    ZeroCurvature (a r) (companion r a) p := by
  have := Fact.mk hp
  intro i j n
  have hc := higher_eq_zero hp.pos (Int.castRingHom (ZMod p)) (q := a r) (A := companion r a)
    (hw.elim (wronskian_ne_zero hp.pos) id)
    (Matrix.ext fun u v => companion_solves (mapRingHom (Int.castRingHom (ZMod p))) derivative (hz v) u) i j n
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc

theorem scalar_of_system (hGK : SystemCriterion) : ScalarCriterion := by
  intro r a ha h
  obtain ⟨p₀,hp₀⟩ := h
  refine integer_scalar hGK a ha ⟨p₀, fun p hge hp => ?_⟩
  obtain ⟨z,hw,hz⟩ := hp₀ p hge hp
  exact scalar_modular_curvature a p hp z hw hz

end PCurvatureLinearODE.Transfer
#print axioms PCurvatureLinearODE.Transfer.scalar_modular_curvature
#print axioms PCurvatureLinearODE.Transfer.scalar_of_system
