/-
Adapted from Cameron-Lyons, rank-one Grothendieck–Katz (Honda–Katz),
lefttosolve2/open-math-agents PR 201497, submitted with Antigravity and
Gemini 4 Neon, Apache-2.0. Source at 88af2aed79ac0cb6dd3c89fe7a9b63fffe2b500c
proofs/wp-grothendieck-katz-p-curvature-conjecture.R1.H1.lean.
Changes by Liuning Peng with OpenAI Codex for D02: replace the connection
hypothesis by the actual numerator test and retain the rational witness.
-/
import PCurvatureLinearODE.HondaReduction
import PCurvatureLinearODE.LocalLog

namespace PCurvatureLinearODE.Honda
open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open PCurvatureLinearODE.Transfer
open scoped Polynomial

lemma eventually_goodLog {K : Type} [Field K] [NumberField K]
    (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K))
    (P₀ Q₀ : K[X]) (P_int Q_int U_int V_int : (𝓞 K)[X]) (d_bez : ℕ)
    (hd_bez : 0 < d_bez) (hP_int_ne : P_int ≠ 0) (hQ_int_ne : Q_int ≠ 0)
    (hP_int_deg : P_int.natDegree = P₀.natDegree) (hQ_int_deg : Q_int.natDegree = Q₀.natDegree)
    (hcross_int : P_int * den = Q_int * num 0 0)
    (hUV_int : U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K))
    (hgood : ∀ᶠ v in cofinite, RatioAt (num 0 0) den v) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v := by
  classical
  filter_upwards [hgood,
    eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hP_int_ne),
    eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hQ_int_ne),
    eventually_not_mem_prime (K := K) (x := (d_bez : 𝓞 K))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_bez))]
    with v hv hPlc hQlc hd_not
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red := Ideal.Quotient.mk v.asIdeal
  have hPlc_ne : red P_int.leadingCoeff ≠ 0 := fun h0 => hPlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hQlc_ne : red Q_int.leadingCoeff ≠ 0 := fun h0 => hQlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hd_ne : red (d_bez : 𝓞 K) ≠ 0 := fun h0 => hd_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hPdeg_v : (P_int.map red).natDegree = P₀.natDegree := by
    rw [natDegree_map_of_lc_ne_zero red hPlc_ne, hP_int_deg]
  have hQdeg_v : (Q_int.map red).natDegree = Q₀.natDegree := by
    rw [natDegree_map_of_lc_ne_zero red hQlc_ne, hQ_int_deg]
  have hPv_ne : P_int.map red ≠ 0 := by
    intro h0
    have := congrArg (fun p : (𝓞 K ⧸ v.asIdeal)[X] => p.coeff P_int.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hPlc_ne this
  have hQv_ne : Q_int.map red ≠ 0 := by
    intro h0
    have := congrArg (fun p : (𝓞 K ⧸ v.asIdeal)[X] => p.coeff Q_int.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hQlc_ne this
  have hcop_v : IsCoprime (P_int.map red) (Q_int.map red) := by
    have hmap := congrArg (Polynomial.map red) hUV_int
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hmap
    refine ⟨Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * U_int.map red,
      Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * V_int.map red, ?_⟩
    calc Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * U_int.map red * P_int.map red +
          Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * V_int.map red * Q_int.map red
        = Polynomial.C (red (d_bez : 𝓞 K))⁻¹ *
            (U_int.map red * P_int.map red + V_int.map red * Q_int.map red) := by ring
      _ = Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * Polynomial.C (red (d_bez : 𝓞 K)) := by rw [hmap]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
  obtain ⟨hden,Av,Bv,hAv,hBv,hlog⟩ := hv
  refine ⟨hPdeg_v,hQdeg_v,hPv_ne,hQv_ne,hcop_v,Av,Bv,hAv,hBv,?_⟩
  apply mul_right_cancel₀ hden
  have hcross := congrArg (Polynomial.map red) hcross_int
  rw [Polynomial.map_mul, Polynomial.map_mul] at hcross
  linear_combination (Av * Bv) * hcross + Q_int.map red * hlog

theorem power_log {K : Type} [Field K] [NumberField K]
    (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K))
    (hden : den ≠ 0) (hsys : systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0)
    (hf : ∃ B, ∀ p ≥ B, Nat.Prime p → ZeroCurvature den num p) :
    ∃ (N : ℕ) (g : RatFunc K), 0 < N ∧ g ≠ 0 ∧
      rationalDerivative g = (N : RatFunc K) *
        systemMatrix (algebraMap (𝓞 K) K) num den 0 0 * g := by
  classical
  have hgood := cofinite_log_of_flat den num hden hf
  obtain ⟨P₀, Q₀, c, P_int, Q_int, U_int, V_int, d_bez, hc, hd_bez, hQ₀_monic, hQ₀_ne, _,
    hP_int_ne, hQ_int_ne, hP_int_deg, hQ_int_deg, hP_int, hQ_int, hcross_int, hUV_int, hf_eq_PQ⟩ :=
    exists_reduced_integral_pair num den hden hsys
  have hgood_log := eventually_goodLog num den P₀ Q₀ P_int Q_int U_int V_int d_bez hd_bez
    hP_int_ne hQ_int_ne hP_int_deg hQ_int_deg hcross_int hUV_int hgood
  have hnebot := cofinite_neBot_heightOneSpectrum K
  have hdeg_lt : P₀.natDegree < Q₀.natDegree := by
    obtain ⟨v, hv⟩ := @Filter.Eventually.exists _ _ _ hnebot hgood_log
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    rcases hv with ⟨hPdeg_v, hQdeg_v, hPv_ne, hQv_ne, _, Av, Bv, hAv, hBv, hpoly_v⟩
    rw [← hPdeg_v, ← hQdeg_v]
    exact natDegree_lt_of_logDeriv hPv_ne hQv_ne hAv hBv hpoly_v
  have hQ₀_sqfree : Squarefree Q₀ := squarefree_of_goodLog hc hQ₀_ne hQ_int hgood_log
  have hQ₀_sep : IsCoprime Q₀ Q₀.derivative := PerfectField.separable_iff_squarefree.mpr hQ₀_sqfree
  have hres : ∀ (q : K[X]), q.Monic → Irreducible q → q ∣ Q₀ →
      ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative) :=
    fun q _ hq_irred hq_dvd => residue_rat_of_goodLog hc hQ₀_sep hP_int hQ_int hgood_log q hq_irred hq_dvd
  obtain ⟨N, g, hNpos, hg_ne, hg_deriv⟩ :=
    partial_fraction_logDeriv hQ₀_monic hQ₀_sqfree hdeg_lt hres
  rw [← hf_eq_PQ] at hg_deriv
  exact ⟨N, g, hNpos, hg_ne, hg_deriv⟩

end PCurvatureLinearODE.Honda
#print axioms PCurvatureLinearODE.Honda.power_log
