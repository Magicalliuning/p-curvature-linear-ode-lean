/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
The differential extension and the descent for constants use
constantterm/gln 9924a353b78b, PCurvature.ReductionToIrreducible.Derivations.
The constants argument follows the last step of AlgebraicBasis.isAlgebraic.
-/
import PCurvature.ReductionToIrreducible.Derivations
import PCurvatureLinearODE.KleinEquation

namespace D02Klein
open Polynomial PCurvatureTheory.Reduce
open scoped PowerSeries
variable {K : Type} [Field K] [CharZero K]

theorem Cover.series (A : Cover) (s : K) (y : K⟦X⟧)
    (he : let x := PowerSeries.X + PowerSeries.C s
          2*((A.d : K⟦X⟧)*A.n)^2*x*(1-x)*PowerSeries.derivative (PowerSeries.derivative y) +
            (A.d : K⟦X⟧)*A.n*((A.d : K⟦X⟧)*A.n -
            2*((A.d : K⟦X⟧)-2+(A.d : K⟦X⟧)*A.n)*x)*PowerSeries.derivative y +
            2*((A.d : K⟦X⟧)-1)*y = 0) :
    IsAlgebraic K[X] y := by
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure K
  let φ := algebraMap K⟦X⟧ Ω
  let D : Derivation ℤ Ω Ω := .mk' E.toIntLinearMap lE
  let _ := (φ.comp (algebraMap K[X] K⟦X⟧)).toAlgebra
  have : IsScalarTower K[X] K⟦X⟧ Ω := .of_algebraMap_eq' rfl
  have : CharZero K⟦X⟧ := (PowerSeries.constantCoeff (R := K)).charZero
  have : CharZero Ω := φ.charZero_iff (FaithfulSMul.algebraMap_injective _ _ ) |>.mp inferInstance
  have hK (f : K[X]) : algebraMap K[X] Ω f = φ f := by
    simp [IsScalarTower.algebraMap_apply K[X] K⟦X⟧ Ω, PowerSeries.algebraMap_apply',φ]
  have : FaithfulSMul K[X] Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun f g h => by
    rw [hK,hK] at h
    exact Polynomial.coe_injective K (FaithfulSMul.algebraMap_injective K⟦X⟧ Ω h)
  have hc (z : Ω) (hz : D z = 0) : IsAlgebraic K[X] z := by
    obtain ⟨p,p0,hp⟩ := lE.constant hE (Algebra.IsAlgebraic.isAlgebraic z) hz
    refine ⟨p.map C,by simpa using p0,?_⟩
    rw [← hp,aeval_def,aeval_def,eval₂_map,eval₂_map]
    congr 1
    exact RingHom.ext fun a => by simp only [RingHom.comp_apply,hK,coe_C,φ]
  let x := PowerSeries.X + PowerSeries.C s
  have hx : D (φ x) = 1 := (hE x).trans (by simp [x])
  rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective K⟦X⟧ Ω)]
  refine A.algebraic D hc (X+C s) (φ x) (φ y) (by rw [hK]; simp [x]) hx ?_
  have hy (u : K⟦X⟧) : D (φ u) = φ (PowerSeries.derivative u) := hE u
  rw [hy,hy]
  simpa only [x,map_add,map_mul,map_pow,map_sub,map_natCast,map_one,map_ofNat,map_zero]
    using congrArg φ he

end D02Klein
#print axioms D02Klein.Cover.series
