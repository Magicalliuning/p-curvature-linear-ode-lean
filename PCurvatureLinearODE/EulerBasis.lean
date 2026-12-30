/-
Copyright 2026 Liuning Peng
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PCurvatureLinearODE.Euler
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial Matrix
open scoped PowerSeries
namespace PCurvatureLinearODE

/-- The rows given by iterates of (X-c)D factor through the ordinary
Wronskian. On powers of X-c the new matrix is a transposed Vandermonde
times an invertible-over-the-fraction-field diagonal matrix. -/
theorem powers_wronskian {K : Type} [Field K] {r : ℕ} (c : ℤ) (m : Fin r → ℕ)
    (hm : Function.Injective (fun j => (m j : K))) :
    (Matrix.of fun i j : Fin r =>
      derivative^[i.val] ((X - C (c : K)) ^ m j)).det ≠ 0 := by
  let z (j : Fin r) := (X - C (c : K)) ^ m j
  let W := Matrix.of fun i j : Fin r => derivative^[i.val] (z j)
  let v (j : Fin r) : K[X] := C (m j : K)
  let F (i : Fin r) := fuchsianEulerCoeff 1 c i.val (fun _ => 0)
  let B := Matrix.of fun i k : Fin r => (F i k.val).map (Int.castRingHom K)
  have hfac : B * W = (vandermonde v)ᵀ * diagonal z := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
    let t (n : ℕ) := (F i n).map (Int.castRingHom K) * derivative^[n] (z j)
    have e : ∑ n ∈ Finset.range (i.val+1), t n = ∑ n ∈ Finset.range r, t n := by
      refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
      intro n _ hn
      have hh : i.val < n := by simp only [Finset.mem_range] at hn; omega
      have hz : F i n = 0 := fuchsianEulerCoeff_gt 1 c i.val _ n hh
      simp [t, hz]
    conv_rhs at e => rw [Finset.sum_range]
    change ∑ k : Fin r, t k.val = _
    rw [← e]
    change evalDiffOp i.val (fun k => (F i k).map (Int.castRingHom K)) (z j) = _
    have h := evalDiffOp_fuchsianEuler_pow (Int.castRingHom K) 1 c (m j) i.val (fun _ => 0)
    simpa [F, z, v] using h
  have hv : (vandermonde v).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr fun _ _ he => hm (Polynomial.C_injective he)
  have hz : (diagonal z).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  intro h
  change W.det = 0 at h
  have e := congrArg Matrix.det hfac
  rw [det_mul, h, mul_zero, det_mul, det_transpose] at e
  exact mul_ne_zero hv hz e.symm

theorem fuchsian_euler_mod_p_basis (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (Matrix.of fun i j : Fin r => Polynomial.derivative^[i.val] (y j)).det ≠ 0 ∧
      ∀ j : Fin r, ∑ i ∈ Finset.range (r + 1),
        (fuchsianEulerCoeff b c r a i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y j) = 0 := by
  let B₀ := b.natAbs + Finset.univ.sup (fun ij : Fin r × Fin r => (a ij.1 - a ij.2).natAbs) + 1
  refine ⟨B₀, fun p hp_ge hp_prime => ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hnat : p ∣ b.natAbs := Int.natCast_dvd.mp hdvd
    have hpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have hlt : b.natAbs < p := by dsimp [B₀] at hp_ge; omega
    exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hnat) hlt
  let m : Fin r → ℕ := fun k => ((a k : ZMod p) * ((b : ZMod p))⁻¹).val
  have hm_eq : ∀ k : Fin r, (b : ZMod p) * ((m k : ℕ) : ZMod p) = (a k : ZMod p) := by
    intro k
    have hval : ((m k : ℕ) : ZMod p) = (a k : ZMod p) * ((b : ZMod p))⁻¹ := ZMod.natCast_zmod_val _
    rw [hval]
    field_simp [hb_ne]
  let y : Fin r → (ZMod p)[X] := fun k => (Polynomial.X - Polynomial.C (c : ZMod p)) ^ (m k)
  have hsol : ∀ k : Fin r,
      ∑ i ∈ Finset.range (r + 1),
        (fuchsianEulerCoeff b c r a i).map (Int.castRingHom (ZMod p)) *
          Polynomial.derivative^[i] (y k) = 0 := by
    intro k
    change evalDiffOp r (fun i => (fuchsianEulerCoeff b c r a i).map (Int.castRingHom (ZMod p))) (y k) = 0
    refine (evalDiffOp_fuchsianEuler_pow (Int.castRingHom (ZMod p)) b c (m k) r a).trans ?_
    have hprod0 : ∏ l : Fin r, ((b : ZMod p) * ((m k : ℕ) : ZMod p) - (a l : ZMod p)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hm_eq k, sub_self]
    simp only [Int.coe_castRingHom, hprod0, map_zero, zero_mul]
  have hinj : Function.Injective (fun k => (m k : ZMod p)) := by
    intro i j he
    dsimp only at he
    by_contra hij
    have hd : (p : ℤ) ∣ a i - a j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← hm_eq i, ← hm_eq j, he, sub_self]
    have hle : (a i - a j).natAbs ≤
        Finset.univ.sup (fun kl : Fin r × Fin r => (a kl.1 - a kl.2).natAbs) :=
      Finset.le_sup (f := fun kl : Fin r × Fin r => (a kl.1 - a kl.2).natAbs) (Finset.mem_univ (i,j))
    have hpos := Int.natAbs_pos.mpr (sub_ne_zero.mpr (hdist.ne hij))
    exact Nat.not_dvd_of_pos_of_lt hpos (by dsimp [B₀] at hp_ge; omega) (Int.natCast_dvd.mp hd)
  exact ⟨y, powers_wronskian c m hinj, hsol⟩

theorem fuchsian_euler_algebraic (hSF : ScalarCriterion)
    (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) :
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (Polynomial.taylor s ((fuchsianEulerCoeff b c r a i).map (Int.castRingHom L)) : L[X]) *
          PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y := by
  obtain ⟨p₀, hp₀⟩ := fuchsian_euler_mod_p_basis b c hb r a hdist
  exact hSF r (fuchsianEulerCoeff b c r a) (fuchsianEulerCoeff_top_ne_zero hb c r a)
    ⟨p₀, fun p hge hp => let ⟨y, hdet, hsol⟩ := hp₀ p hge hp; ⟨y, Or.inr hdet, hsol⟩⟩

end PCurvatureLinearODE
#print axioms PCurvatureLinearODE.powers_wronskian
#print axioms PCurvatureLinearODE.fuchsian_euler_mod_p_basis
#print axioms PCurvatureLinearODE.fuchsian_euler_algebraic
