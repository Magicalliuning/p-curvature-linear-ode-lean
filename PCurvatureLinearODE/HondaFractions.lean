/-
Ported from Cameron-Lyons, rank-one Grothendieck–Katz (Honda–Katz),
lefttosolve2/open-math-agents PR 201497. Original submission credits
Antigravity and Gemini 4 Neon. Apache 2.0, see LICENSE.
Source proofs/wp-grothendieck-katz-p-curvature-conjecture.R1.H1.lean
at 88af2aed79ac0cb6dd3c89fe7a9b63fffe2b500c.
D02 modifications by Liuning Peng with OpenAI Codex: selective imports,
Lean 4.34.1 port, module and namespace changes, and exposed helper lemmas.
These arithmetic results are credited to the original proof.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace PCurvatureLinearODE.Honda
open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open NumberField.InfinitePlace NumberField.Units
open scoped Polynomial
/-- Formal differentiation of a rational function over its constant field. -/
noncomputable def rationalDerivative {F : Type*} [Field F] (f : RatFunc F) :
    RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F)
    (f.num.derivative * f.denom - f.num * f.denom.derivative) /
      (algebraMap (Polynomial F) (RatFunc F) f.denom) ^ 2

/-- A coefficient matrix obtained from polynomial numerators and a common denominator. -/
noncomputable def systemMatrix {R F : Type*} [CommRing R] [Field F] {n : ℕ}
    (map : R →+* F) (num : Matrix (Fin n) (Fin n) (Polynomial R)) (den : Polynomial R) :
    Matrix (Fin n) (Fin n) (RatFunc F) :=
  fun i j => algebraMap (Polynomial F) (RatFunc F) ((num i j).map map) /
    algebraMap (Polynomial F) (RatFunc F) (den.map map)

/- ### Part 1: Basic rational-derivative and polynomial helpers -/

lemma ratDeriv_div_algebraMap {F : Type*} [Field F] (p q : F[X]) (hq : q ≠ 0) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  change rationalDerivative f = _
  have hden0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hdiv_eq : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    RatFunc.num_div_denom f
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp hdiv_eq
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congr_arg Polynomial.derivative hpoly
    simpa [Polynomial.derivative_mul] using hd
  have hcross : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    have hsub1 : (f.num.derivative * q + f.num * q.derivative) -
        (p.derivative * f.denom + p * f.denom.derivative) = 0 := sub_eq_zero.mpr hderiv
    have hsub2 : f.num * q - p * f.denom = 0 := sub_eq_zero.mpr hpoly
    calc (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2
        = (p.derivative * q - p * q.derivative) * f.denom ^ 2 +
            (f.denom * q) * ((f.num.derivative * q + f.num * q.derivative) -
              (p.derivative * f.denom + p * f.denom.derivative)) -
            (f.denom.derivative * q + q.derivative * f.denom) * (f.num * q - p * f.denom) := by
          ring
      _ = (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
          rw [hsub1, hsub2, mul_zero, mul_zero, add_zero, sub_zero]
  unfold rationalDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hden0) (pow_ne_zero 2 hq0)]
  have hmap := congr_arg (algebraMap F[X] (RatFunc F)) hcross
  simpa [map_mul, map_pow] using hmap

lemma ratDeriv_algebraMap {F : Type*} [Field F] (p : F[X]) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) p.derivative := by
  have hp : algebraMap F[X] (RatFunc F) p =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) 1 := by simp
  rw [hp, ratDeriv_div_algebraMap p 1 one_ne_zero]
  simp

lemma ratDeriv_one {F : Type*} [Field F] : rationalDerivative (1 : RatFunc F) = 0 := by
  have h1 : (1 : RatFunc F) = algebraMap F[X] (RatFunc F) 1 := by simp
  rw [h1, ratDeriv_algebraMap]
  simp

lemma ratDeriv_mul {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f * g) = f * rationalDerivative g + g * rationalDerivative f := by
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd
  have hprod : f * g = algebraMap F[X] (RatFunc F) (f.num * g.num) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hrhs : f * rationalDerivative g + g * rationalDerivative f =
      (algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom) *
        rationalDerivative g +
      (algebraMap F[X] (RatFunc F) g.num / algebraMap F[X] (RatFunc F) g.denom) *
        rationalDerivative f := by
    rw [RatFunc.num_div_denom f, RatFunc.num_div_denom g]
  rw [hprod, ratDeriv_div_algebraMap _ _ (mul_ne_zero hfd hgd), hrhs]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

lemma ratDeriv_inv {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0) :
    rationalDerivative f⁻¹ = - rationalDerivative f / f ^ 2 := by
  have h := ratDeriv_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, ratDeriv_one] at h
  have h2 : f * rationalDerivative f⁻¹ = - (f⁻¹ * rationalDerivative f) := eq_neg_of_add_eq_zero_left h.symm
  field_simp [hf] at h2 ⊢
  linear_combination h2

lemma ratDeriv_zpow {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0) (m : ℤ) :
    rationalDerivative (f ^ m) / f ^ m = (m : RatFunc F) * (rationalDerivative f / f) := by
  have aux : ∀ n : ℕ, rationalDerivative (f ^ n) / f ^ n = (n : RatFunc F) * (rationalDerivative f / f) := by
    intro n
    induction n with
    | zero => simp [ratDeriv_one]
    | succ n ih =>
      rw [pow_succ, ratDeriv_mul]
      have hfn : f ^ n ≠ 0 := pow_ne_zero n hf
      have h1 : rationalDerivative (f ^ n) = (n : RatFunc F) * (rationalDerivative f / f) * f ^ n := by
        rw [← ih, div_mul_cancel₀ _ hfn]
      rw [h1, Nat.cast_succ]
      field_simp [hf, hfn]
      ring
  cases m with
  | ofNat n => simpa using aux n
  | negSucc n =>
    rw [zpow_negSucc, ratDeriv_inv (pow_ne_zero (n + 1) hf)]
    have hfn : f ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hf
    have h1 := aux (n + 1)
    have h2 : rationalDerivative (f ^ (n + 1)) =
        ((n + 1 : ℕ) : RatFunc F) * (rationalDerivative f / f) * f ^ (n + 1) := by
      rw [← h1, div_mul_cancel₀ _ hfn]
    rw [h2, Int.cast_negSucc]
    push_cast
    field_simp [hf, hfn]

/- ### Part 7: Partial fractions and main theorem (Rank-1 Grothendieck-Katz) -/

lemma exists_finset_monic_irred_prod {K : Type} [Field K] :
    ∀ (n : ℕ) (Q : K[X]), Q.natDegree ≤ n → Q.Monic → Squarefree Q →
      ∃ S : Finset K[X], (∀ q ∈ S, q.Monic ∧ Irreducible q) ∧ ∏ q ∈ S, q = Q := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q hdeg hmon _
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_le_zero hdeg)
    exact ⟨∅, by simp, by simp [hQ1]⟩
  | succ n ih =>
    intro Q hdeg hmon hsq
    by_cases h0 : Q.natDegree = 0
    · exact ih Q (by omega) hmon hsq
    · have hQnotu : ¬ IsUnit Q := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      obtain ⟨q₀, hq₀_irred, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQnotu hmon.ne_zero
      let lc := q₀.leadingCoeff
      have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₀_irred.ne_zero
      let q : K[X] := Polynomial.C lc⁻¹ * q₀
      have hq_monic : q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc0]
      have hq_assoc : Associated q₀ q :=
        ⟨Units.mkOfMulEqOne (Polynomial.C lc⁻¹) (Polynomial.C lc)
          (by rw [← map_mul, inv_mul_cancel₀ hlc0, map_one]), by simp [q, mul_comm]⟩
      have hq_irred : Irreducible q := hq_assoc.irreducible hq₀_irred
      have hq_dvd : q ∣ Q := hq_assoc.dvd_iff_dvd_left.mp hq₀_dvd
      obtain ⟨R, hQR⟩ := hq_dvd
      have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hmon.ne_zero)
      have hR_monic : R.Monic := by
        have h1 := congrArg Polynomial.leadingCoeff hQR
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at h1
        exact h1.symm
      have hR_sq : Squarefree R := fun x hx => hsq x (dvd_trans hx ⟨q, by rw [hQR]; ring⟩)
      have hq_pos : 0 < q.natDegree := by
        by_contra hle
        have hd0 : q.natDegree = 0 := by omega
        exact hq_irred.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq_irred.ne_zero, hd0]; rfl))
      have hR_deg : R.natDegree ≤ n := by
        have h1 := congrArg Polynomial.natDegree hQR
        rw [Polynomial.natDegree_mul hq_irred.ne_zero hR_ne] at h1
        omega
      obtain ⟨S', hS', hprod'⟩ := ih R hR_deg hR_monic hR_sq
      have hq_not_mem : q ∉ S' := by
        intro hmem
        have hqR : q ∣ R := hprod' ▸ Finset.dvd_prod_of_mem _ hmem
        obtain ⟨T, hRT⟩ := hqR
        have hq2 : q * q ∣ Q := ⟨T, by rw [hQR, hRT]; ring⟩
        exact hq_irred.not_isUnit (hsq q hq2)
      refine ⟨insert q S', ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨hq_monic, hq_irred⟩
        · exact hS' s hs'
      · rw [Finset.prod_insert hq_not_mem, hprod', ← hQR]

lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ S, f i).derivative = ∑ i ∈ S, (f i).derivative * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

lemma isCoprime_of_distinct_monic_irred {K : Type} [Field K] {q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hi₁ : Irreducible q₁) (hm₂ : q₂.Monic) (hi₂ : Irreducible q₂)
    (hne : q₁ ≠ q₂) : IsCoprime q₁ q₂ := by
  classical
  obtain ⟨g, hg_eq⟩ : ∃ g, g = EuclideanDomain.gcd q₁ q₂ := ⟨_, rfl⟩
  have hg1 : g ∣ q₁ := hg_eq ▸ EuclideanDomain.gcd_dvd_left q₁ q₂
  have hg2 : g ∣ q₂ := hg_eq ▸ EuclideanDomain.gcd_dvd_right q₁ q₂
  obtain ⟨c, hc⟩ := hg1
  have hgu : IsUnit g := by
    rcases hi₁.isUnit_or_isUnit hc with hu | hcu
    · exact hu
    · exfalso
      obtain ⟨uc, huc⟩ := hcu
      have hassoc1 : Associated g q₁ := ⟨uc, by rw [huc, hc]⟩
      have hq1_dvd_q2 : q₁ ∣ q₂ := hassoc1.dvd_iff_dvd_left.mp hg2
      have hassoc12 : Associated q₁ q₂ := hi₁.associated_of_dvd hi₂ hq1_dvd_q2
      exact hne (Polynomial.eq_of_monic_of_associated hm₁ hm₂ hassoc12)
  obtain ⟨u, hu⟩ := hgu
  refine ⟨((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA q₁ q₂,
    ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB q₁ q₂, ?_⟩
  calc ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA q₁ q₂ * q₁ +
        ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB q₁ q₂ * q₂
      = ((u⁻¹ : K[X]ˣ) : K[X]) * (q₁ * EuclideanDomain.gcdA q₁ q₂ + q₂ * EuclideanDomain.gcdB q₁ q₂) := by ring
    _ = ((u⁻¹ : K[X]ˣ) : K[X]) * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hg_eq]
    _ = ((u⁻¹ : K[X]ˣ) : K[X]) * (u : K[X]) := by rw [hu]
    _ = 1 := Units.inv_mul u

lemma partial_fraction_logDeriv {K : Type} [Field K] [CharZero K]
    {P₀ Q₀ : K[X]} (hQ₀_monic : Q₀.Monic) (hQ₀_sqfree : Squarefree Q₀)
    (hdeg : P₀.natDegree < Q₀.natDegree)
    (hres : ∀ (q : K[X]), q.Monic → Irreducible q → q ∣ Q₀ →
      ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative)) :
    ∃ (N : ℕ) (g : RatFunc K), 0 < N ∧ g ≠ 0 ∧
      rationalDerivative g = (N : RatFunc K) *
        (algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀) * g := by
  classical
  obtain ⟨S, hS, hQ₀_prod⟩ := exists_finset_monic_irred_prod Q₀.natDegree Q₀ le_rfl hQ₀_monic hQ₀_sqfree
  have hS_monic : ∀ q ∈ S, q.Monic := fun q hq => (hS q hq).1
  have hS_irred : ∀ q ∈ S, Irreducible q := fun q hq => (hS q hq).2
  have hS_dvd : ∀ q ∈ S, q ∣ Q₀ := fun q hq => hQ₀_prod ▸ Finset.dvd_prod_of_mem _ hq
  let r_of : K[X] → ℚ := fun q =>
    if h : q ∈ S then Classical.choose (hres q (hS_monic q h) (hS_irred q h) (hS_dvd q h)) else 0
  have hr_spec : ∀ q ∈ S, q ∣ (P₀ - Polynomial.C (r_of q : K) * Q₀.derivative) := by
    intro q hq
    simpa only [r_of, dif_pos hq] using
      Classical.choose_spec (hres q (hS_monic q hq) (hS_irred q hq) (hS_dvd q hq))
  let R : K[X] := ∑ q ∈ S, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s
  have hQ₀_deriv : Q₀.derivative = ∑ q ∈ S, q.derivative * ∏ s ∈ S.erase q, s := by
    rw [← hQ₀_prod]
    exact derivative_finset_prod S id
  have hdiff_dvd : ∀ q ∈ S, q ∣ (P₀ - R) := by
    intro q hq
    have hR_mod : q ∣ (R - Polynomial.C (r_of q : K) * Q₀.derivative) := by
      rw [hQ₀_deriv, Finset.mul_sum]
      have hsub : R - ∑ s ∈ S, Polynomial.C (r_of q : K) * (s.derivative * ∏ t ∈ S.erase s, t) =
          ∑ s ∈ S, (Polynomial.C (r_of s : K) - Polynomial.C (r_of q : K)) *
            s.derivative * ∏ t ∈ S.erase s, t := by
        dsimp only [R]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsub]
      refine Finset.dvd_sum fun s hs => ?_
      by_cases hsq : s = q
      · subst hsq; simp
      · have hq_in : q ∈ S.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsq, hq⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq_in) _
    have h1 := hr_spec q hq
    have heq : P₀ - R = (P₀ - Polynomial.C (r_of q : K) * Q₀.derivative) -
        (R - Polynomial.C (r_of q : K) * Q₀.derivative) := by ring
    rw [heq]
    exact dvd_sub h1 hR_mod
  have hQ₀_dvd_diff : Q₀ ∣ (P₀ - R) := by
    rw [← hQ₀_prod]
    refine Finset.prod_dvd_of_coprime ?_ hdiff_dvd
    intro q₁ hq₁ q₂ hq₂ hne
    exact isCoprime_of_distinct_monic_irred (hS_monic q₁ hq₁) (hS_irred q₁ hq₁)
      (hS_monic q₂ hq₂) (hS_irred q₂ hq₂) hne
  have hR_deg : R.natDegree < Q₀.natDegree ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      have hterm_lt : ∀ q ∈ S, (Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s).natDegree <
          Q₀.natDegree ∨ Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s = 0 := by
        intro q hq
        by_cases hz : Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s = 0
        · exact Or.inr hz
        · left
          have hq'0 : q.derivative ≠ 0 := fun h0 => hz (by simp [h0])
          have hprod0 : ∏ s ∈ S.erase q, s ≠ 0 := fun h0 => hz (by simp [h0])
          have hr0 : Polynomial.C (r_of q : K) ≠ 0 := fun h0 => hz (by simp [h0])
          have hq_pos : 0 < q.natDegree := by
            by_contra h0
            have hd0 : q.natDegree = 0 := by omega
            exact (hS_irred q hq).not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
              (by rw [Polynomial.degree_eq_natDegree (hS_irred q hq).ne_zero, hd0]; rfl))
          have hQsplit : Q₀ = q * ∏ s ∈ S.erase q, s := by
            rw [← hQ₀_prod, ← Finset.mul_prod_erase S (fun x => x) hq]
          have hQdeg_split : Q₀.natDegree = q.natDegree + (∏ s ∈ S.erase q, s).natDegree := by
            rw [hQsplit, Polynomial.natDegree_mul (hS_irred q hq).ne_zero hprod0]
          rw [Polynomial.natDegree_mul (mul_ne_zero hr0 hq'0) hprod0,
            Polynomial.natDegree_mul hr0 hq'0, Polynomial.natDegree_C, zero_add, hQdeg_split]
          have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
          omega
      have hle_max : ∀ T : Finset K[X], (∀ q ∈ T, q ∈ S) →
          (∑ q ∈ T, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s).natDegree < Q₀.natDegree ∨
          (∑ q ∈ T, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s) = 0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => exact Or.inr (by simp)
        | @insert q T hqT ih =>
          rw [Finset.sum_insert hqT]
          have h1 := hterm_lt q (hT q (Finset.mem_insert_self q T))
          have h2 := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2))
          · rw [h2, add_zero]; exact Or.inl h1
          · rw [h1, zero_add]; exact Or.inl h2
          · rw [h1, h2, add_zero]; exact Or.inr rfl
      exact (hle_max S (fun _ h => h)).resolve_right hR0
  have hP₀_eq_R : P₀ = R := by
    by_contra hne
    have hdiff0 : P₀ - R ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd hQ₀_dvd_diff hdiff0
    rcases hR_deg with hRlt | hR0
    · have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le P₀ R) (max_lt hdeg hRlt)
      omega
    · rw [hR0, sub_zero] at hle; omega
  let N : ℕ := ∏ q ∈ S, (r_of q).den
  have hNpos : 0 < N := Finset.prod_pos fun q _ => (r_of q).pos
  let m_of : K[X] → ℤ := fun q => (r_of q).num * ((N / (r_of q).den : ℕ) : ℤ)
  have hm_eq : ∀ q ∈ S, (m_of q : K) = (N : K) * (r_of q : K) := by
    intro q hq
    have hdvd : (r_of q).den ∣ N := Finset.dvd_prod_of_mem _ hq
    have hq_rat : ((r_of q).num : ℚ) * ((N / (r_of q).den : ℕ) : ℚ) = (N : ℚ) * r_of q := by
      have hmul : ((N / (r_of q).den : ℕ) : ℚ) * ((r_of q).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc ((r_of q).num : ℚ) * ((N / (r_of q).den : ℕ) : ℚ)
          = (r_of q * ((r_of q).den : ℚ)) * ((N / (r_of q).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (N : ℚ) * r_of q := by rw [mul_assoc, mul_comm ((r_of q).den : ℚ), hmul]; ring
    have hK := congrArg (algebraMap ℚ K) hq_rat
    simp only [map_mul, map_intCast, map_natCast, Rat.cast_natCast] at hK
    dsimp only [m_of]
    rw [Int.cast_mul, Int.cast_natCast]
    exact hK
  let g : RatFunc K := ∏ q ∈ S, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)
  have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hS_irred q hq).ne_zero)
  have hlog_prod : ∀ T : Finset K[X], (∀ q ∈ T, q ∈ S) →
      rationalDerivative (∏ q ∈ T, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)) /
        (∏ q ∈ T, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)) =
      ∑ q ∈ T, (m_of q : RatFunc K) *
        (algebraMap K[X] (RatFunc K) q.derivative / algebraMap K[X] (RatFunc K) q) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [ratDeriv_one]
    | @insert q T hqT ih =>
      rw [Finset.prod_insert hqT, Finset.sum_insert hqT, ratDeriv_mul]
      have hq_ne : algebraMap K[X] (RatFunc K) q ≠ 0 :=
        RatFunc.algebraMap_ne_zero (hS_irred q (hT q (Finset.mem_insert_self q T))).ne_zero
      have hqm_ne : (algebraMap K[X] (RatFunc K) q) ^ (m_of q) ≠ 0 := zpow_ne_zero _ hq_ne
      have hprod_ne : ∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s hs =>
          zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hS_irred s (hT s (Finset.mem_insert_of_mem hs))).ne_zero)
      have h1 := ratDeriv_zpow hq_ne (m_of q)
      rw [ratDeriv_algebraMap] at h1
      have h2 := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      have hdiv_add :
          ((algebraMap K[X] (RatFunc K) q) ^ (m_of q) *
              rationalDerivative (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) +
            (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) *
              rationalDerivative ((algebraMap K[X] (RatFunc K) q) ^ (m_of q))) /
          ((algebraMap K[X] (RatFunc K) q) ^ (m_of q) *
            ∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) =
          rationalDerivative ((algebraMap K[X] (RatFunc K) q) ^ (m_of q)) /
            (algebraMap K[X] (RatFunc K) q) ^ (m_of q) +
          rationalDerivative (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) /
            (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) := by
        field_simp [hqm_ne, hprod_ne]
        ring
      rw [hdiv_add, h1, h2]
  have hlog_g : rationalDerivative g / g =
      (N : RatFunc K) * (algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀) := by
    rw [hlog_prod S (fun _ h => h), hP₀_eq_R]
    dsimp only [R]
    rw [map_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hQsplit : Q₀ = q * ∏ s ∈ S.erase q, s := by
      rw [← hQ₀_prod, ← Finset.mul_prod_erase S (fun x => x) hq]
    have hq_ne : algebraMap K[X] (RatFunc K) q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (hS_irred q hq).ne_zero
    have hprod_ne : algebraMap K[X] (RatFunc K) (∏ s ∈ S.erase q, s) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs =>
        (hS_irred s (Finset.mem_of_mem_erase hs)).ne_zero)
    have hC_eq : algebraMap K[X] (RatFunc K) (Polynomial.C (r_of q : K)) =
        algebraMap K (RatFunc K) (r_of q : K) := by
      rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    have hm_rf : (m_of q : RatFunc K) =
        (N : RatFunc K) * algebraMap K (RatFunc K) (r_of q : K) := by
      have h1 := congrArg (algebraMap K (RatFunc K)) (hm_eq q hq)
      simpa using h1
    rw [hQsplit, map_mul, map_mul, map_mul, hC_eq, hm_rf]
    field_simp [hq_ne, hprod_ne]
  refine ⟨N, g, hNpos, hg_ne, ?_⟩
  rw [← hlog_g, div_mul_cancel₀ _ hg_ne]


end PCurvatureLinearODE.Honda
#print axioms PCurvatureLinearODE.Honda.partial_fraction_logDeriv
