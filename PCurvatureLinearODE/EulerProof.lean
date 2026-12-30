/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.EulerEigen
public import PCurvatureLinearODE.FormalEuler
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-!
For distinct exponents, splitting off one Euler factor reduces the order.
The correction is an eigenfunction divided by the product of differences
of the exponents. The only divisions take place in the constant field.
-/
noncomputable section
namespace D02Euler
open PCurvatureLinearODE Polynomial
open scoped PowerSeries
variable {K : Type} [Field K] [CharZero K]

theorem E_int (s : K) (z : ℤ) : E s (C z) = PowerSeries.C (z : K) := by
  change ((taylor s ((C z).map (Int.castRingHom K)) : K[X]) : K⟦X⟧) = _
  simp only [Polynomial.map_C,taylor_C,Polynomial.coe_C,Int.coe_castRingHom]

theorem E_shift (s : K) (b c : ℤ) : E s (C b * (X - C c)) =
    ((C (b : K) * (X - C ((c : K) - s)) : K[X]) : K⟦X⟧) := by
  rw [map_mul,map_sub,E_int,E_int]
  have ex : E s X = PowerSeries.X + PowerSeries.C s := by
    change ((taylor s (X.map (Int.castRingHom K)) : K[X]) : K⟦X⟧) = _
    simp
  simp only [ex,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,map_sub]
  ring

theorem act_linear (s : K) (b c : ℤ) (r : ℕ) (a : Fin r → ℤ) (y z : K⟦X⟧) (u : K) :
    act s b c r a (y - PowerSeries.C u * z) =
      act s b c r a y - PowerSeries.C u * act s b c r a z := by
  induction r with
  | zero => simp only [act_zero]
  | succ r ih =>
    rw [act_succ,act_succ s b c r a y,act_succ s b c r a z,ih]
    simp [theta]
    <;> ring

theorem act_eigen (s : K) (b c d : ℤ) (r : ℕ) (a : Fin r → ℤ) (z : K⟦X⟧)
    (h : theta s b c z = PowerSeries.C (d : K) * z) :
    act s b c r a z = PowerSeries.C (∏ i, ((d : K) - a i)) * z := by
  induction r with
  | zero => simp [act_zero]
  | succ r ih =>
    rw [act_succ,ih,Fin.prod_univ_succ,E_int]
    have e (u : K) : theta s b c (PowerSeries.C u * z) =
        PowerSeries.C u * theta s b c z := by simp [theta,mul_left_comm]
    rw [e,h,map_mul,map_sub]
    ring

theorem euler_split (s : K) (b c : ℤ) (hb : b ≠ 0) (r : ℕ) (a : Fin r → ℤ)
    (hdist : Function.Injective a) (y : K⟦X⟧)
    (he : act s b c r a y = 0) : IsAlgebraic K[X] y := by
  induction r generalizing y with
  | zero =>
    rw [act_zero] at he
    rw [he]
    exact isAlgebraic_zero
  | succ r ih =>
    let a' : Fin r → ℤ := fun i => a i.succ
    let z := act s b c r a' y
    let u : K := ∏ i : Fin r, ((a 0 : K) - a' i)
    have hu : u ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (hdist (Int.cast_injective h.symm))
    rw [act_succ, E_int] at he
    have hz : theta s b c z = PowerSeries.C (a 0 : K) * z := sub_eq_zero.mp he
    have ha : IsAlgebraic K[X] z := by
      unfold theta at hz
      rw [E_shift] at hz
      exact euler_eigen_algebraic (a := a 0) hb ((c : K) - s) (by simpa only [Polynomial.coe_C] using hz)
    have hx : IsAlgebraic K[X] (y - PowerSeries.C u⁻¹ * z) := by
      apply ih a' (hdist.comp (Fin.succ_injective _))
      rw [act_linear, act_eigen s b c (a 0) r a' z hz]
      change z - PowerSeries.C u⁻¹ * (PowerSeries.C u * z) = 0
      rw [← mul_assoc,← map_mul, inv_mul_cancel₀ hu,map_one,one_mul,sub_self]
    let : FaithfulSMul K[X] K⟦X⟧ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y h => by
        simpa [PowerSeries.algebraMap_apply'] using h
    let R := Subalgebra.algebraicClosure K[X] K⟦X⟧
    have hc : PowerSeries.C u⁻¹ ∈ R := by
      rw [← Polynomial.coe_C]
      simpa [PowerSeries.algebraMap_apply'] using R.algebraMap_mem (Polynomial.C u⁻¹)
    have hu' := R.add_mem hx (R.mul_mem hc ha)
    rw [sub_add_cancel] at hu'
    exact hu'

end D02Euler
