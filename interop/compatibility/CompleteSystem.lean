/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

import compatibility.OneColumn
import PCurvature.EquivalentForms.Eisenstein

/-! A single omega-integral column, complemented by algebraic columns.
The auxiliary family need not come with a common window. -/
namespace D02Ordinary
open Matrix PowerSeries PCurvatureTheory PCurvatureTheory.Reduce
open PCurvatureLinearODE.Transfer
open scoped Polynomial

variable {r : ℕ}

theorem common_window {Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧} (j : Fin r)
    (known : ∀ i k, k ≠ j → IsAlgebraic ℚ[X] (Y i k))
    (ω : Nat.Primes → ℤ) (hs : omegaSuperlinear ω)
    (hi : ∀ i, omegaIntegral ω (coeff · (Y i j))) :
    ∃ η : Nat.Primes → ℤ, omegaSuperlinear η ∧
      ∀ i k, omegaIntegral η (coeff · (Y i k)) := by
  classical
  have ex (i k : Fin r) : ∃ M : ℕ, 0 < M ∧ ∀ n, k ≠ j →
      IsIntegral ℤ ((M : ℚ)^(n+1) * coeff n (Y i k)) := by
    by_cases e : k = j
    · exact ⟨1,one_pos,fun _ h => (h e).elim⟩
    obtain ⟨M,hM,h⟩ := PCurvatureTheory.eisenstein (known i k e)
    exact ⟨M,hM,fun n _ => h n⟩
  choose M hM he using ex
  let B := Finset.univ.sup fun x : Fin r × Fin r => M x.1 x.2
  let η (p : Nat.Primes) := if (p : ℕ) ≤ B then (-1 : ℤ) else ω p
  refine ⟨η,?_,?_⟩
  · unfold omegaSuperlinear at *
    refine hs.congr' ?_
    filter_upwards [(Filter.eventually_gt_atTop B).comap ((↑) : Nat.Primes → ℕ)] with p hp
    change B < (p : ℕ) at hp
    simp [η,not_le.mpr hp]
  intro i k p n hn
  change (n : ℤ) ≤ η p at hn
  by_cases h : (p : ℕ) ≤ B
  · simp [η,h] at hn; omega
  rw [show η p = ω p from ite_eq_right h] at hn
  by_cases e : k = j
  · subst k; exact hi i p n hn
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hlt : M i k < (p : ℕ) :=
    lt_of_le_of_lt (Finset.le_sup (f := fun x : Fin r × Fin r => M x.1 x.2)
      (Finset.mem_univ (i,k))) (lt_of_not_ge h)
  have hv : padicNorm p (((M i k)^(n+1) : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).mpr (fun hd =>
      Nat.not_dvd_of_pos_of_lt (hM i k) hlt (p.2.dvd_of_dvd_pow hd))
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (he i k n e)
  have hh : (a : ℚ) = (((M i k)^(n+1) : ℕ) : ℚ) * coeff n (Y i k) := by
    rw [Nat.cast_pow]
    exact ha
  have hle := padicNorm.of_int (p := (p : ℕ)) a
  rw [hh,padicNorm.mul,hv,one_mul] at hle
  exact D02Det.den_coprime_of_bounded p.2 _ hle

theorem ordinary_complete (q : ℤ[X]) (A : Matrix (Fin r) (Fin r) ℤ[X])
    (hq : q.coeff 0 ≠ 0) (Y : Matrix (Fin r) (Fin r) ℚ⟦X⟧)
    (hne : Y.det ≠ 0)
    (he : ∀ i j, PCurvatureLinearODE.Transfer.expand q * derivative (Y i j) =
      ∑ k, PCurvatureLinearODE.Transfer.expand (A i k) * Y k j)
    (j : Fin r) (known : ∀ i k, k ≠ j → IsAlgebraic ℚ[X] (Y i k))
    (ω : Nat.Primes → ℤ) (hs : omegaSuperlinear ω)
    (hi : ∀ i, omegaIntegral ω (coeff · (Y i j))) :
    ∀ i k, IsAlgebraic ℚ[X] (Y i k) := by
  obtain ⟨η,hη,hy⟩ := common_window j known ω hs hi
  have flat := zero_curvature_of_fundamental_matrix q A Y hne he hη hy
  obtain ⟨S,hq',hA,hS⟩ := scaled_flat q A hq flat
  have sy : S.Solves Y := by
    rw [Sys.Solves,hq',hA]
    exact Matrix.ext he
  have hu : IsUnit Y.det := by
    rw [sy.eq_fund_mul,Matrix.det_mul] at hne ⊢
    refine ((Matrix.isUnit_iff_isUnit_det _).mp S.isUnit_fund).mul ?_
    let M := Y.map (constantCoeff (R := ℚ))
    have h : (M.map (C (R := ℚ))).det ≠ 0 := right_ne_zero_of_mul hne
    have e : (M.map (C (R := ℚ))).det = C M.det := (RingHom.map_det _ _).symm
    rw [e] at h
    change IsUnit (M.map (C (R := ℚ))).det
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (fun h₀ => h (by rw [h₀, map_zero]))).map _
  have hq0 : q ≠ 0 := fun e => hq (by rw [e,Polynomial.coeff_zero])
  have hdet := D02Det.determinant_algebraic q A hq0 Y (Matrix.ext he) η hη hy
  exact complete_column Y (ser S.A) S.q (by simpa using S.q_ne_zero)
    (coe_mem_alg _) (ser_alg _) sy hu hdet (almost_of_flat S hS Y sy) j known

end D02Ordinary
#print axioms D02Ordinary.common_window
#print axioms D02Ordinary.ordinary_complete
