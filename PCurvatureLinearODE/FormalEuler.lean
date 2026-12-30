/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.Euler

/-! Euler composition after base change to a power series ring.
The expansion map may be centered anywhere. -/
noncomputable section
namespace D02Euler
open PCurvatureLinearODE Polynomial
open scoped PowerSeries
variable {K : Type} [Field K] [CharZero K]

def E (s : K) : ℤ[X] →+* K⟦X⟧ :=
  coeToPowerSeries.ringHom.comp ((taylorAlgHom s).toRingHom.comp (mapRingHom (Int.castRingHom K)))

theorem expand_derivative (s : K) (q : ℤ[X]) :
    PowerSeries.derivative (E s q) = E s (derivative q) := by
  change PowerSeries.derivative ((taylor s (q.map (Int.castRingHom K)) : K[X]) : K⟦X⟧) =
    ((taylor s ((derivative q).map (Int.castRingHom K)) : K[X]) : K⟦X⟧)
  rw [PowerSeries.derivative_coe,taylor_apply,taylor_apply,derivative_comp,derivative_map]
  simp

def op (s : K) (r : ℕ) (u : ℕ → ℤ[X]) (y : K⟦X⟧) : K⟦X⟧ :=
  ∑ i ∈ Finset.range (r+1), E s (u i) * PowerSeries.derivative^[i] y

theorem op_step (s : K) (b c a : ℤ) (r : ℕ) (u : ℕ → ℤ[X])
    (h : u (r+1) = 0) (y : K⟦X⟧) :
    op s (r+1) (eulerStep b c a u) y =
      E s (C b * (X - C c)) * PowerSeries.derivative (op s r u y) -
        E s (C a) * op s r u y := by
  let L := E s (C b * (X - C c))
  let A := E s (C a)
  let w (i : ℕ) := PowerSeries.derivative^[i] y
  let t (i : ℕ) := (L * E s (derivative (u i)) - A * E s (u i)) * w i
  let v (i : ℕ) := L * E s (u i) * w (i+1)
  have h1 : op s (r+1) (eulerStep b c a u) y =
      (∑ i ∈ Finset.range (r+1+1), t i) + ∑ i ∈ Finset.range (r+1), v i := by
    unfold op
    rw [Finset.sum_range_succ', Finset.sum_range_succ' t, add_right_comm,
      ← Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eulerStep,map_add,map_mul,map_sub,t,v,w,L,A]
      ring
    · simp only [eulerStep,map_add,map_mul,map_sub,t,w,L,A]
  rw [h1,Finset.sum_range_succ t, show t (r+1) = 0 by simp [t,h],add_zero,
    ← Finset.sum_add_distrib]
  unfold op
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [t,v,L,A,w, Derivation.leibniz, smul_eq_mul,expand_derivative,
    Function.iterate_succ_apply']
  ring

def act (s : K) (b c : ℤ) (r : ℕ) (a : Fin r → ℤ) :=
  op s r (fuchsianEulerCoeff b c r a)

def theta (s : K) (b c : ℤ) (y : K⟦X⟧) :=
  E s (C b * (X - C c)) * PowerSeries.derivative y

theorem act_zero (s : K) (b c : ℤ) (a : Fin 0 → ℤ) (y : K⟦X⟧) : act s b c 0 a y = y := by
  simp [act,op,fuchsianEulerCoeff]

theorem act_succ (s : K) (b c : ℤ) (r : ℕ) (a : Fin (r+1) → ℤ) (y : K⟦X⟧) :
    act s b c (r+1) a y = theta s b c (act s b c r (fun i => a i.succ) y) -
      E s (C (a 0)) * act s b c r (fun i => a i.succ) y := by
  unfold act theta
  rw [fuchsianEulerCoeff,op_step _ _ _ _ _ _ (fuchsianEulerCoeff_gt _ _ _ _ _ (Nat.lt_succ_self r))]

end D02Euler
#print axioms D02Euler.op_step
#print axioms D02Euler.act_succ
