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
import PCurvatureLinearODE.HondaRationality
import PCurvatureLinearODE.HondaFractions

namespace PCurvatureLinearODE.Honda
open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open NumberField.InfinitePlace NumberField.Units
open scoped Polynomial
/- ### Part 5: Polynomial clearing of denominators and algebraic properties from a.e. primes -/

lemma exists_integral_clear_poly {K : Type*} [Field K] [NumberField K] (p : K[X]) :
    ∃ (c : ℕ) (p₁ : (𝓞 K)[X]), 0 < c ∧
      p₁.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * p := by
  classical
  have hcoeff : ∀ k ∈ p.support, ∃ (n : ℕ) (a : 𝓞 K), 0 < n ∧ (a : K) = (n : K) * p.coeff k := by
    intro k _
    obtain ⟨n, hn, hint⟩ := exists_nat_mul_isIntegral (p.coeff k)
    exact ⟨n, ⟨(n : K) * p.coeff k, hint⟩, hn, rfl⟩
  let n_k : ℕ → ℕ := fun k => if h : k ∈ p.support then Classical.choose (hcoeff k h) else 1
  let a_k : ℕ → 𝓞 K := fun k =>
    if h : k ∈ p.support then Classical.choose (Classical.choose_spec (hcoeff k h)) else 0
  have hspec : ∀ k ∈ p.support, 0 < n_k k ∧ (a_k k : K) = (n_k k : K) * p.coeff k := by
    intro k hk
    simpa only [n_k, a_k, dif_pos hk] using Classical.choose_spec (Classical.choose_spec (hcoeff k hk))
  let c : ℕ := ∏ k ∈ p.support, n_k k
  have hc : 0 < c := Finset.prod_pos fun k hk => (hspec k hk).1
  let p₁ : (𝓞 K)[X] := ∑ k ∈ p.support,
    Polynomial.monomial k (((c / n_k k : ℕ) : 𝓞 K) * a_k k)
  refine ⟨c, p₁, hc, ?_⟩
  rw [Polynomial.map_sum]
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial, ↓reduceIte,
        map_mul, map_natCast]
      have hdvd : n_k k ∣ c := Finset.dvd_prod_of_mem _ hk
      have hmul : ((c / n_k k : ℕ) : K) * (n_k k : K) = (c : K) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hak : algebraMap (𝓞 K) K (a_k k) = (n_k k : K) * p.coeff k := (hspec k hk).2
      rw [hak, ← mul_assoc, hmul]
    · intro j _ hjk
      simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]
    · intro hnk; exact absurd hk hnk
  · have hk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hk0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]

lemma cofinite_neBot_heightOneSpectrum (K : Type*) [Field K] [NumberField K] :
    (cofinite : Filter (HeightOneSpectrum (𝓞 K))).NeBot := by
  classical
  rw [Filter.neBot_iff]
  intro hbot
  have hfin : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).Finite := by
    have hmem : (∅ : Set (HeightOneSpectrum (𝓞 K))) ∈ (cofinite : Filter (HeightOneSpectrum (𝓞 K))) := by
      rw [hbot]; exact Filter.mem_bot
    simpa using Filter.mem_cofinite.mp hmem
  let M0 : ℕ := ∏ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (M0 + 1)
  have hspan_ne : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≠ ⊤ := by
    intro htop
    have h1 : (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))).absNorm = p ^ Module.finrank ℤ (𝓞 K) :=
      Ideal.absNorm_span_natCast p
    rw [htop, Ideal.absNorm_top] at h1
    have hfr : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have hgt1 : 1 < p ^ Module.finrank ℤ (𝓞 K) := one_lt_pow₀ hp_prime.one_lt (by omega)
    omega
  obtain ⟨Q, hQmax, hpQ⟩ := Ideal.exists_le_maximal _ hspan_ne
  have hQne : Q ≠ ⊥ := by
    intro hbotQ
    have hp_mem : (p : 𝓞 K) ∈ Q := hpQ (Ideal.subset_span (Set.mem_singleton _))
    rw [hbotQ, Ideal.mem_bot] at hp_mem
    have : (p : K) = 0 := congrArg Subtype.val hp_mem
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp this)
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQmax.isPrime, hQne⟩
  have hp_dvd : p ∣ Ideal.absNorm v.asIdeal := by
    haveI : v.asIdeal.IsMaximal := hQmax
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := hpQ (Ideal.subset_span (Set.mem_singleton _))
    have h0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp_mem
    have hchar : ringChar (𝓞 K ⧸ v.asIdeal) = p :=
      ((Nat.dvd_prime hp_prime).mp (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
    have hnorm0 : (Ideal.absNorm v.asIdeal : 𝓞 K ⧸ v.asIdeal) = 0 := by
      have := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.absNorm_mem v.asIdeal)
      simpa using this
    rw [← hchar]
    exact ringChar.dvd hnorm0
  have hv_mem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr trivial
  have hpdvdM : p ∣ M0 := dvd_trans hp_dvd (Finset.dvd_prod_of_mem _ hv_mem)
  have hM0_pos : 0 < M0 := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  have := Nat.le_of_dvd hM0_pos hpdvdM
  omega

lemma natDegree_lt_of_logDeriv {F : Type*} [Field F] {P Q A B : F[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    P.natDegree < Q.natDegree := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  have hPA : P * (A * B) ≠ 0 := mul_ne_zero hP hAB
  have hnum0 : A.derivative * B - A * B.derivative ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact hPA heq
  have hdeg_eq := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul hP hAB, Polynomial.natDegree_mul hQ hnum0] at hdeg_eq
  have hdeg_lt : (A.derivative * B - A * B.derivative).natDegree < (A * B).natDegree := by
    have h1 : (A.derivative * B).natDegree < (A * B).natDegree ∨ A.derivative * B = 0 := by
      by_cases hAd : A.derivative = 0
      · exact Or.inr (by simp [hAd])
      · left
        rw [Polynomial.natDegree_mul hAd hB, Polynomial.natDegree_mul hA hB]
        have hpos : 0 < A.natDegree := by
          by_contra h0
          have hd0 : A.natDegree = 0 := by omega
          have hA_eq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hA_eq, Polynomial.derivative_C] at hAd
          exact hAd rfl
        have hlt := Polynomial.natDegree_derivative_lt (by omega : A.natDegree ≠ 0)
        omega
    have h2 : (A * B.derivative).natDegree < (A * B).natDegree ∨ A * B.derivative = 0 := by
      by_cases hBd : B.derivative = 0
      · exact Or.inr (by simp [hBd])
      · left
        rw [Polynomial.natDegree_mul hA hBd, Polynomial.natDegree_mul hA hB]
        have hpos : 0 < B.natDegree := by
          by_contra h0
          have hd0 : B.natDegree = 0 := by omega
          have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hB_eq, Polynomial.derivative_C] at hBd
          exact hBd rfl
        have hlt := Polynomial.natDegree_derivative_lt (by omega : B.natDegree ≠ 0)
        omega
    have hsub_le := Polynomial.natDegree_sub_le (A.derivative * B) (A * B.derivative)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact lt_of_le_of_lt hsub_le (max_lt h1 h2)
    · rw [h2, sub_zero]; exact h1
    · rw [h1, zero_sub, Polynomial.natDegree_neg]; exact h2
    · rw [h1, h2, sub_self] at hnum0; exact absurd rfl hnum0
  omega

lemma factor_out_irred {F : Type*} [Field F] {q : F[X]} (hq : Irreducible q)
    (P : F[X]) (hP : P ≠ 0) :
    ∃ (a : ℕ) (P₀ : F[X]), P = q ^ a * P₀ ∧ ¬ q ∣ P₀ := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hdvd : q ∣ P
    · obtain ⟨R, rfl⟩ := hdvd
      have hR0 : R ≠ 0 := right_ne_zero_of_mul hP
      have hq_pos : 0 < q.natDegree := by
        by_contra h0
        have : q.natDegree = 0 := by omega
        exact hq.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq.ne_zero, this]; rfl))
      have hR_lt : R.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hq.ne_zero hR0]
        omega
      obtain ⟨a, P₀, hR_eq, hnd⟩ := ih R.natDegree hR_lt R hR0 rfl
      refine ⟨a + 1, P₀, ?_, hnd⟩
      rw [hR_eq, pow_succ']; ring
    · exact ⟨0, P, by simp, hdvd⟩

lemma not_sq_dvd_of_logDeriv {F : Type*} [Field F] {P Q A B q : F[X]}
    (hcop : IsCoprime P Q) (hA : A ≠ 0) (hB : B ≠ 0) (hq : Irreducible q)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    ¬ (q ^ 2 ∣ Q) := by
  intro hq2
  have hqp : Prime q := hq.prime
  have hndP : ¬ q ∣ P := by
    intro hqP
    obtain ⟨U, V, hUV⟩ := hcop
    have hqQ : q ∣ Q := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
    have hq1 : q ∣ 1 := by
      rw [← hUV]
      exact dvd_add (dvd_mul_of_dvd_right hqP U) (dvd_mul_of_dvd_right hqQ V)
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  obtain ⟨a, A₀, rfl, hndA₀⟩ := factor_out_irred hq A hA
  obtain ⟨b, B₀, rfl, hndB₀⟩ := factor_out_irred hq B hB
  have hAB0 : ¬ q ∣ (A₀ * B₀) := fun hd => (hqp.dvd_or_dvd hd).elim hndA₀ hndB₀
  have hnum_dvd : q ^ (a + b - 1) ∣
      ((q ^ a * A₀).derivative * (q ^ b * B₀) - (q ^ a * A₀) * (q ^ b * B₀).derivative) := by
    by_cases hab : a + b = 0
    · rw [hab]; simp
    · rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_pow]
      have h1 : q ^ (a + b - 1) ∣ Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ * (q ^ b * B₀) := by
        cases a with
        | zero => simp
        | succ a' =>
          have he : a' + b = a' + 1 + b - 1 := by omega
          refine ⟨Polynomial.C ((a' + 1 : ℕ) : F) * q.derivative * A₀ * B₀, ?_⟩
          rw [show a' + 1 - 1 = a' by omega, ← he, pow_add]; ring
      have h2 : q ^ (a + b - 1) ∣ q ^ a * A₀.derivative * (q ^ b * B₀) := by
        refine dvd_trans (pow_dvd_pow q (by omega : a + b - 1 ≤ a + b)) ?_
        refine ⟨A₀.derivative * B₀, ?_⟩; rw [pow_add]; ring
      have h3 : q ^ (a + b - 1) ∣ (q ^ a * A₀) * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀) := by
        cases b with
        | zero => simp
        | succ b' =>
          have he : a + b' = a + (b' + 1) - 1 := by omega
          refine ⟨Polynomial.C ((b' + 1 : ℕ) : F) * q.derivative * A₀ * B₀, ?_⟩
          rw [show b' + 1 - 1 = b' by omega, ← he, pow_add]; ring
      have h4 : q ^ (a + b - 1) ∣ (q ^ a * A₀) * (q ^ b * B₀.derivative) := by
        refine dvd_trans (pow_dvd_pow q (by omega : a + b - 1 ≤ a + b)) ?_
        refine ⟨A₀ * B₀.derivative, ?_⟩; rw [pow_add]; ring
      have hexp :
          (Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ + q ^ a * A₀.derivative) * (q ^ b * B₀) -
            q ^ a * A₀ * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀ + q ^ b * B₀.derivative) =
          (Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ * (q ^ b * B₀) + q ^ a * A₀.derivative * (q ^ b * B₀)) -
            (q ^ a * A₀ * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀) + q ^ a * A₀ * (q ^ b * B₀.derivative)) := by
        ring
      rw [hexp]
      exact dvd_sub (dvd_add h1 h2) (dvd_add h3 h4)
  have htotal : q ^ (a + b + 1) ∣ P * (q ^ a * A₀ * (q ^ b * B₀)) := by
    rw [heq]
    have hmul := mul_dvd_mul hq2 hnum_dvd
    rw [← pow_add] at hmul
    exact dvd_trans (pow_dvd_pow q (by omega : a + b + 1 ≤ 2 + (a + b - 1))) hmul
  have hrearr : P * (q ^ a * A₀ * (q ^ b * B₀)) = q ^ (a + b) * (P * (A₀ * B₀)) := by
    rw [pow_add]; ring
  rw [hrearr, pow_succ] at htotal
  obtain ⟨C, hC⟩ := htotal
  have hqab0 : q ^ (a + b) ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hcancel : P * (A₀ * B₀) = q * C := mul_left_cancel₀ hqab0 (by rw [hC, mul_assoc])
  have hqdvd : q ∣ P * (A₀ * B₀) := ⟨C, hcancel⟩
  exact (hqp.dvd_or_dvd hqdvd).elim hndP hAB0

lemma residue_in_prime_subfield_of_logDeriv {F : Type*} [Field F] {P Q A B : F[X]}
    (hcop : IsCoprime P Q) (hA : A ≠ 0) (hB : B ≠ 0) (α : F)
    (hQα : Q.eval α = 0) (hQ'α : Q.derivative.eval α ≠ 0)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    P.eval α / Q.derivative.eval α ∈ Set.range (Int.cast : ℤ → F) := by
  have hlin_irred : Irreducible (Polynomial.X - Polynomial.C α) :=
    Polynomial.irreducible_X_sub_C α
  obtain ⟨S, hQS⟩ := (Polynomial.dvd_iff_isRoot).mpr hQα
  have hSα : S.eval α = Q.derivative.eval α := by
    have hd := congrArg Polynomial.derivative hQS
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
    have hev := congrArg (Polynomial.eval α) hd
    simp at hev
    exact hev.symm
  obtain ⟨a, A₀, rfl, hndA₀⟩ := factor_out_irred hlin_irred A hA
  obtain ⟨b, B₀, rfl, hndB₀⟩ := factor_out_irred hlin_irred B hB
  have hA₀α : A₀.eval α ≠ 0 := fun h0 => hndA₀ ((Polynomial.dvd_iff_isRoot).mpr h0)
  have hB₀α : B₀.eval α ≠ 0 := fun h0 => hndB₀ ((Polynomial.dvd_iff_isRoot).mpr h0)
  have hPα : P.eval α ≠ 0 := by
    intro h0
    obtain ⟨U, V, hUV⟩ := hcop
    have hev := congrArg (Polynomial.eval α) hUV
    simp [h0, hQα] at hev
  have hab_pos : 1 ≤ a + b := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    have hev := congrArg (Polynomial.eval α) heq
    simp [hQα] at hev
    rcases hev with h1 | h2 | h3
    · exact hPα h1
    · exact hA₀α h2
    · exact hB₀α h3
  let Lx := Polynomial.X - Polynomial.C α
  have hLx_ne : Lx ≠ 0 := Polynomial.X_sub_C_ne_zero α
  have hLx_deriv : Lx.derivative = 1 := Polynomial.derivative_X_sub_C α
  have hnum_eq :
      (Lx ^ a * A₀).derivative * (Lx ^ b * B₀) - (Lx ^ a * A₀) * (Lx ^ b * B₀).derivative =
      Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
        Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative)) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_pow, hLx_deriv]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add,
          Nat.add_sub_cancel, zero_sub, mul_one]
        rw [pow_succ']
        ring
    | succ a' =>
      cases b with
      | zero =>
        simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, add_zero,
          Nat.add_sub_cancel, sub_zero, mul_one]
        rw [pow_succ']
        ring
      | succ b' =>
        have h1 : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
        have h2 : a' + 1 - 1 = a' := by omega
        have h3 : b' + 1 - 1 = b' := by omega
        rw [h1, h2, h3]
        simp only [pow_succ, pow_add, mul_one]
        ring
  rw [hnum_eq, hQS] at heq
  have hrearrL : P * (Lx ^ a * A₀ * (Lx ^ b * B₀)) = Lx ^ (a + b) * (P * A₀ * B₀) := by
    rw [pow_add]; ring
  have hrearrR : Lx * S * (Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
      Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) =
      Lx ^ (a + b) * (S * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
        Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) := by
    have hpow : Lx * Lx ^ (a + b - 1) = Lx ^ (a + b) := by
      rw [← pow_succ', Nat.sub_add_cancel hab_pos]
    calc Lx * S * (Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
            Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative)))
        = (Lx * Lx ^ (a + b - 1)) * (S * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
            Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) := by ring
      _ = _ := by rw [hpow]
  rw [hrearrL, hrearrR] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero (a + b) hLx_ne) heq
  have hev := congrArg (Polynomial.eval α) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Lx, Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
  rw [hSα] at hev
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  push_cast
  rw [eq_div_iff hQ'α]
  have hABne : A₀.eval α * B₀.eval α ≠ 0 := mul_ne_zero hA₀α hB₀α
  apply mul_right_cancel₀ hABne
  linear_combination -hev

def GoodLogAt {K : Type} [Field K] [NumberField K]
    (P₀ Q₀ : K[X]) (P_int Q_int : (𝓞 K)[X]) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red := Ideal.Quotient.mk v.asIdeal
  (P_int.map red).natDegree = P₀.natDegree ∧
  (Q_int.map red).natDegree = Q₀.natDegree ∧
  P_int.map red ≠ 0 ∧ Q_int.map red ≠ 0 ∧
  IsCoprime (P_int.map red) (Q_int.map red) ∧
  ∃ A B : (𝓞 K ⧸ v.asIdeal)[X], A ≠ 0 ∧ B ≠ 0 ∧
    P_int.map red * (A * B) = Q_int.map red * (A.derivative * B - A * B.derivative)

lemma squarefree_of_goodLog {K : Type} [Field K] [NumberField K]
    {P₀ Q₀ : K[X]} {P_int Q_int : (𝓞 K)[X]} {c : ℕ} (hc : 0 < c)
    (hQ₀_ne : Q₀ ≠ 0)
    (hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀)
    (hgood_log : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v) :
    Squarefree Q₀ := by
  classical
  intro q hq2
  by_contra hnotu
  have hq_ne : q ≠ 0 := fun h0 => hQ₀_ne (by obtain ⟨R, hR⟩ := hq2; simp [h0] at hR; exact hR)
  have hq_deg : 0 < q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    exact hnotu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hq_ne, hd0]; rfl))
  obtain ⟨R, hQR⟩ := hq2
  obtain ⟨cq, q₁, hcq, hq₁⟩ := exists_integral_clear_poly q
  obtain ⟨cR, R₁, hcR, hR₁⟩ := exists_integral_clear_poly R
  have hq₁_ne : q₁ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hq₁
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcq))) hq_ne hq₁.symm
  have hq₁_deg : q₁.natDegree = q.natDegree := by
    have h1 := congrArg Polynomial.natDegree hq₁
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcq))] at h1
    exact h1
  have hrel : Polynomial.C ((cq ^ 2 * cR : ℕ) : 𝓞 K) * Q_int =
      Polynomial.C (c : 𝓞 K) * (q₁ ^ 2 * R₁) := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_pow, map_natCast, map_natCast, hQ_int, hq₁, hR₁, hQR]
    simp only [Nat.cast_mul, Nat.cast_pow, Polynomial.C_eq_natCast, map_natCast]
    ring
  have hnebot := cofinite_neBot_heightOneSpectrum K
  have hev_bad : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, False := by
    filter_upwards [hgood_log,
      eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne),
      eventually_not_mem_prime (K := K) (x := ((cq ^ 2 * cR : ℕ) : 𝓞 K))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (pow_pos hcq 2) hcR)))]
      with v hv hqlc hc_not
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let red := Ideal.Quotient.mk v.asIdeal
    rcases hv with ⟨_, _, _, _, hcop_v, Av, Bv, hAv, hBv, hpoly_v⟩
    have hqlc_ne : red q₁.leadingCoeff ≠ 0 := fun h0 => hqlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hc_ne : red ((cq ^ 2 * cR : ℕ) : 𝓞 K) ≠ 0 := fun h0 => hc_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hqv_deg : (q₁.map red).natDegree = q.natDegree := by
      rw [natDegree_map_of_lc_ne_zero red hqlc_ne, hq₁_deg]
    have hqv_ne : q₁.map red ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hqv_deg; omega
    have hqv_notu : ¬ IsUnit (q₁.map red) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨g_irred, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hqv_notu hqv_ne
    have hmap := congrArg (Polynomial.map red) hrel
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_pow] at hmap
    have hq2_dvd_Qv : (q₁.map red) ^ 2 ∣ Q_int.map red := by
      refine ⟨Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ *
        Polynomial.C (red (c : 𝓞 K)) * R₁.map red, ?_⟩
      have h1 := congrArg (fun p => Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ * p) hmap
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h1
      calc Q_int.map red
          = Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ * Polynomial.C (red (c : 𝓞 K)) *
              (q₁.map red) ^ 2 * R₁.map red := by simpa [mul_assoc] using h1
        _ = (q₁.map red) ^ 2 * (Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ *
              Polynomial.C (red (c : 𝓞 K)) * R₁.map red) := by ring
    have hg2_dvd_Qv : g_irred ^ 2 ∣ Q_int.map red := dvd_trans (pow_dvd_pow_of_dvd hg_dvd 2) hq2_dvd_Qv
    exact not_sq_dvd_of_logDeriv hcop_v hAv hBv hg_irred hpoly_v hg2_dvd_Qv
  obtain ⟨_, hF⟩ := @Filter.Eventually.exists _ _ _ hnebot hev_bad
  exact hF

lemma residue_rat_of_goodLog {K : Type} [Field K] [NumberField K]
    {P₀ Q₀ : K[X]} {P_int Q_int : (𝓞 K)[X]} {c : ℕ} (hc : 0 < c)
    (hQ₀_sep : IsCoprime Q₀ Q₀.derivative)
    (hP_int : P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀)
    (hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀)
    (hgood_log : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v)
    (q : K[X]) (hq_irred : Irreducible q) (hq_dvd : q ∣ Q₀) :
    ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative) := by
  classical
  letI : Fact (Irreducible q) := ⟨hq_irred⟩
  let E : Type := AdjoinRoot q
  haveI : FiniteDimensional K E := (AdjoinRoot.powerBasis hq_irred.ne_zero).finite
  haveI : FiniteDimensional ℚ E := Module.Finite.trans K E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : NumberField E := ⟨⟩
  let α : E := AdjoinRoot.root q
  have hQ₀_α : Polynomial.aeval α Q₀ = 0 := by
    obtain ⟨S, rfl⟩ := hq_dvd
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hQ₀'_α : Polynomial.aeval α Q₀.derivative ≠ 0 := by
    intro h0
    obtain ⟨U, V, hUV⟩ := hQ₀_sep
    have := congrArg (Polynomial.aeval α) hUV
    simp [hQ₀_α, h0] at this
  let r : E := Polynomial.aeval α P₀ / Polynomial.aeval α Q₀.derivative
  obtain ⟨mα, hmα, hα_int⟩ := exists_nat_mul_isIntegral α
  let α_int : 𝓞 E := ⟨(mα : E) * α, hα_int⟩
  let d_max : ℕ := max P_int.natDegree Q_int.natDegree
  let ιE : 𝓞 K →+* 𝓞 E :=
    { toFun := fun a => ⟨algebraMap K E (a : K), IsIntegral.map (IsScalarTower.toAlgHom ℤ K E) a.2⟩
      map_one' := Subtype.ext (map_one (algebraMap K E))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap K E) (a : K) (b : K))
      map_zero' := Subtype.ext (map_zero (algebraMap K E))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap K E) (a : K) (b : K)) }
  let homEval : (𝓞 K)[X] → 𝓞 E := fun f =>
    ∑ i ∈ Finset.range (d_max + 1), ιE (f.coeff i) * α_int ^ i * ((mα : 𝓞 E) ^ (d_max - i))
  have hhomEval : ∀ f : (𝓞 K)[X], f.natDegree ≤ d_max →
      (homEval f : E) = (mα : E) ^ d_max * Polynomial.aeval α (f.map (algebraMap (𝓞 K) K)) := by
    intro f hfdeg
    dsimp only [homEval]
    push_cast
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.eval₂_eq_sum_range' (f := (algebraMap K E).comp (algebraMap (𝓞 K) K)) (x := α)
        (n := d_max + 1) (Nat.lt_succ_of_le hfdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (mα : E) ^ i * (mα : E) ^ (d_max - i) = (mα : E) ^ d_max := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    change algebraMap K E (f.coeff i : K) * ((mα : E) * α) ^ i * (mα : E) ^ (d_max - i) =
      (mα : E) ^ d_max * (algebraMap K E (f.coeff i : K) * α ^ i)
    rw [mul_pow]
    calc algebraMap K E (f.coeff i : K) * ((mα : E) ^ i * α ^ i) * (mα : E) ^ (d_max - i)
        = ((mα : E) ^ i * (mα : E) ^ (d_max - i)) * (algebraMap K E (f.coeff i : K) * α ^ i) := by ring
      _ = (mα : E) ^ d_max * (algebraMap K E (f.coeff i : K) * α ^ i) := by rw [hpow]
  let b_E : 𝓞 E := homEval P_int
  let c_E : 𝓞 E := homEval Q_int.derivative
  have hQ'_deg_le : Q_int.derivative.natDegree ≤ d_max := by
    have h1 := Polynomial.natDegree_derivative_le Q_int
    have h2 : Q_int.natDegree ≤ d_max := le_max_right _ _
    omega
  have hb_E : (b_E : E) = (mα : E) ^ d_max * ((c : E) * Polynomial.aeval α P₀) := by
    rw [hhomEval P_int (le_max_left _ _), hP_int, map_mul, Polynomial.aeval_C]
    simp
  have hc_E : (c_E : E) = (mα : E) ^ d_max * ((c : E) * Polynomial.aeval α Q₀.derivative) := by
    rw [hhomEval Q_int.derivative hQ'_deg_le, ← Polynomial.derivative_map, hQ_int,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    simp
  have hc_E_ne : c_E ≠ 0 := by
    intro h0
    have hE0 : (c_E : E) = 0 := congrArg Subtype.val h0
    rw [hc_E] at hE0
    have hm0 : (mα : E) ^ d_max ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmα))
    have hc0 : (c : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    exact mul_ne_zero hm0 (mul_ne_zero hc0 hQ₀'_α) hE0
  have hcr_E : (c_E : E) * r = (b_E : E) := by
    rw [hb_E, hc_E]
    dsimp only [r]
    rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ hQ₀'_α]
  have hred_E : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      letI : w.asIdeal.IsMaximal := w.isMaximal
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      Ideal.Quotient.mk w.asIdeal c_E ≠ 0 →
        Ideal.Quotient.mk w.asIdeal b_E / Ideal.Quotient.mk w.asIdeal c_E ∈
          Set.range (Int.cast : ℤ → 𝓞 E ⧸ w.asIdeal) := by
    have hbadK_fin : {v : HeightOneSpectrum (𝓞 K) | ¬ GoodLogAt P₀ Q₀ P_int Q_int v}.Finite :=
      Filter.eventually_cofinite.mp hgood_log
    let N_badK : ℕ := ∏ v ∈ hbadK_fin.toFinset, Ideal.absNorm v.asIdeal
    have hN_badK_pos : 0 < N_badK := Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
    filter_upwards [
      eventually_not_mem_prime (K := E) (x := (N_badK : 𝓞 E))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_badK_pos)),
      eventually_not_mem_prime (K := E) (x := (mα : 𝓞 E))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmα))]
      with w hw_good hw_mα hc_E_w
    have hwmax : w.asIdeal.IsMaximal := w.isMaximal
    letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let redE := Ideal.Quotient.mk w.asIdeal
    let vI : Ideal (𝓞 K) := w.asIdeal.comap ιE
    have hvI_prime : vI.IsPrime := Ideal.IsPrime.comap ιE
    have hvI_ne : vI ≠ ⊥ := by
      intro hbot
      have hmem := Ideal.absNorm_mem w.asIdeal
      have hn0 : Ideal.absNorm w.asIdeal ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
      have hin : (Ideal.absNorm w.asIdeal : 𝓞 K) ∈ vI := by
        change ιE (Ideal.absNorm w.asIdeal : 𝓞 K) ∈ w.asIdeal
        simpa using hmem
      rw [hbot, Ideal.mem_bot] at hin
      have hK0 : (Ideal.absNorm w.asIdeal : K) = 0 := congrArg Subtype.val hin
      exact hn0 (Nat.cast_eq_zero.mp hK0)
    let v : HeightOneSpectrum (𝓞 K) := ⟨vI, hvI_prime, hvI_ne⟩
    have hv_good : v ∉ hbadK_fin.toFinset := by
      intro hv_bad
      have hmem_v : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
      have hmem_w : (Ideal.absNorm v.asIdeal : 𝓞 E) ∈ w.asIdeal := by
        have : ιE (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ w.asIdeal := hmem_v
        simpa using this
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem
        (fun u : HeightOneSpectrum (𝓞 K) => Ideal.absNorm u.asIdeal) hv_bad
      have hN_w : (N_badK : 𝓞 E) ∈ w.asIdeal := by
        dsimp only [N_badK]
        rw [ht, Nat.cast_mul]
        exact w.asIdeal.mul_mem_right _ hmem_w
      exact hw_good hN_w
    have hv_prop : GoodLogAt P₀ Q₀ P_int Q_int v := by
      by_contra hnot
      exact hv_good (hbadK_fin.mem_toFinset.mpr hnot)
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let redK := Ideal.Quotient.mk v.asIdeal
    rcases hv_prop with ⟨_, _, _, _, hcop_v, Av, Bv, hAv, hBv, hpoly_v⟩
    let j : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 E ⧸ w.asIdeal) :=
      Ideal.Quotient.lift v.asIdeal (redE.comp ιE) (fun a ha => (Ideal.Quotient.eq_zero_iff_mem).mpr ha)
    have hj_comp : j.comp redK = redE.comp ιE := by ext a; rfl
    have hmap_j : ∀ f : (𝓞 K)[X], (f.map redK).map j = f.map (redE.comp ιE) := fun f => by
      rw [Polynomial.map_map, hj_comp]
    let AE := Av.map j
    let BE := Bv.map j
    have hAE : AE ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).mpr hAv
    have hBE : BE ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).mpr hBv
    have hcop_E : IsCoprime (P_int.map (redE.comp ιE)) (Q_int.map (redE.comp ιE)) := by
      rw [← hmap_j, ← hmap_j]
      exact hcop_v.map (Polynomial.mapRingHom j)
    have hpoly_E : P_int.map (redE.comp ιE) * (AE * BE) =
        Q_int.map (redE.comp ιE) * (AE.derivative * BE - AE * BE.derivative) := by
      have h1 := congrArg (Polynomial.map j) hpoly_v
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ← Polynomial.derivative_map,
        hmap_j, hmap_j] at h1
      exact h1
    have hmα_w : redE (mα : 𝓞 E) ≠ 0 := fun h0 => hw_mα ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    let α_w : 𝓞 E ⧸ w.asIdeal := redE α_int / redE (mα : 𝓞 E)
    have hhom_eval_w : ∀ f : (𝓞 K)[X], f.natDegree ≤ d_max →
        redE (homEval f) = (redE (mα : 𝓞 E)) ^ d_max * (f.map (redE.comp ιE)).eval α_w := by
      intro f hfdeg
      dsimp only [homEval]
      rw [map_sum, Polynomial.eval_eq_sum_range' (n := d_max + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hfdeg)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, Polynomial.coeff_map, RingHom.comp_apply]
      have hpow : (redE (mα : 𝓞 E)) ^ i * (redE (mα : 𝓞 E)) ^ (d_max - i) =
          (redE (mα : 𝓞 E)) ^ d_max := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      dsimp only [α_w]
      rw [div_pow]
      field_simp [hmα_w]
      calc redE (ιE (f.coeff i)) * redE α_int ^ i * redE (mα : 𝓞 E) ^ (d_max - i) *
            redE (mα : 𝓞 E) ^ i
          = redE (ιE (f.coeff i)) * redE α_int ^ i *
              (redE (mα : 𝓞 E) ^ i * redE (mα : 𝓞 E) ^ (d_max - i)) := by ring
        _ = redE (ιE (f.coeff i)) * redE α_int ^ i * redE (mα : 𝓞 E) ^ d_max := by rw [hpow]
    have hQ_w_0 : (Q_int.map (redE.comp ιE)).eval α_w = 0 := by
      have hhom0 : homEval Q_int = 0 := by
        apply Subtype.ext
        change (homEval Q_int : E) = 0
        rw [hhomEval Q_int (le_max_right _ _), hQ_int, map_mul, Polynomial.aeval_C, hQ₀_α,
          mul_zero, mul_zero]
      have h1 := hhom_eval_w Q_int (le_max_right _ _)
      rw [hhom0, map_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d_max hmα_w)
    have hred_b : redE b_E = (redE (mα : 𝓞 E)) ^ d_max * (P_int.map (redE.comp ιE)).eval α_w :=
      hhom_eval_w P_int (le_max_left _ _)
    have hred_c : redE c_E =
        (redE (mα : 𝓞 E)) ^ d_max * (Q_int.map (redE.comp ιE)).derivative.eval α_w := by
      have h1 := hhom_eval_w Q_int.derivative hQ'_deg_le
      rwa [← Polynomial.derivative_map] at h1
    have hQ'_w_ne : (Q_int.map (redE.comp ιE)).derivative.eval α_w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hred_c
      exact hc_E_w hred_c
    have hdiv_eq : redE b_E / redE c_E =
        (P_int.map (redE.comp ιE)).eval α_w / (Q_int.map (redE.comp ιE)).derivative.eval α_w := by
      rw [hred_b, hred_c]
      exact mul_div_mul_left _ _ (pow_ne_zero d_max hmα_w)
    rw [hdiv_eq]
    exact residue_in_prime_subfield_of_logDeriv hcop_E hAE hBE α_w hQ_w_0 hQ'_w_ne hpoly_E
  obtain ⟨r_rat, hr_rat⟩ := rat_of_cofinite_prime_subfield r ⟨b_E, c_E, hc_E_ne, hcr_E, hred_E⟩
  refine ⟨r_rat, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  change Polynomial.aeval α (P₀ - Polynomial.C (r_rat : K) * Q₀.derivative) = 0
  rw [map_sub, map_mul, Polynomial.aeval_C]
  have hr_cast : (algebraMap K E) (r_rat : K) = (r_rat : E) := by simp
  rw [hr_cast, ← hr_rat]
  dsimp only [r]
  rw [div_mul_cancel₀ _ hQ₀'_α, sub_self]

lemma exists_reduced_integral_pair {K : Type} [Field K] [NumberField K]
    (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K))
    (hden : den ≠ 0) (hsys : systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0) :
    ∃ (P₀ Q₀ : K[X]) (c : ℕ) (P_int Q_int U_int V_int : (𝓞 K)[X]) (d_bez : ℕ),
      0 < c ∧ 0 < d_bez ∧ Q₀.Monic ∧ Q₀ ≠ 0 ∧ P₀ ≠ 0 ∧
      P_int ≠ 0 ∧ Q_int ≠ 0 ∧
      P_int.natDegree = P₀.natDegree ∧ Q_int.natDegree = Q₀.natDegree ∧
      P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀ ∧
      Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀ ∧
      P_int * den = Q_int * num 0 0 ∧
      U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K) ∧
      systemMatrix (algebraMap (𝓞 K) K) num den 0 0 =
        algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ := by
  classical
  obtain ⟨P_raw, hP_raw_eq⟩ : ∃ p, p = (num 0 0).map (algebraMap (𝓞 K) K) := ⟨_, rfl⟩
  obtain ⟨Q_raw, hQ_raw_eq⟩ : ∃ q, q = den.map (algebraMap (𝓞 K) K) := ⟨_, rfl⟩
  have hQ_raw0 : Q_raw ≠ 0 := by
    rw [hQ_raw_eq]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hden
  have hP_raw0 : P_raw ≠ 0 := by
    intro h0
    apply hsys
    ext i j
    fin_cases i; fin_cases j
    change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
      algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) = 0
    rw [← hP_raw_eq, h0, map_zero, zero_div]
  obtain ⟨g_gcd, hg_eq⟩ : ∃ g, g = EuclideanDomain.gcd P_raw Q_raw := ⟨_, rfl⟩
  have hg_ne : g_gcd ≠ 0 := fun h0 =>
    hQ_raw0 ((EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq.symm.trans h0)).2)
  obtain ⟨P', hP'⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_left P_raw Q_raw
  obtain ⟨Q', hQ'⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_right P_raw Q_raw
  have hQ'0 : Q' ≠ 0 := right_ne_zero_of_mul (hQ' ▸ hQ_raw0)
  have hP'0 : P' ≠ 0 := right_ne_zero_of_mul (hP' ▸ hP_raw0)
  let lcQ : K := Q'.leadingCoeff
  have hlcQ0 : lcQ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ'0
  obtain ⟨P₀, hP₀_eq⟩ : ∃ p, p = Polynomial.C lcQ⁻¹ * P' := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀_eq⟩ : ∃ q, q = Polynomial.C lcQ⁻¹ * Q' := ⟨_, rfl⟩
  have hQ₀_monic : Q₀.Monic := by
    rw [hQ₀_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlcQ0]
  have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
  have hP₀_ne : P₀ ≠ 0 := hP₀_eq ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlcQ0)) hP'0
  have hcop₀ : IsCoprime P₀ Q₀ := by
    have hcop' : IsCoprime P' Q' := by
      refine ⟨EuclideanDomain.gcdA P_raw Q_raw, EuclideanDomain.gcdB P_raw Q_raw, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g_gcd * (EuclideanDomain.gcdA P_raw Q_raw * P' + EuclideanDomain.gcdB P_raw Q_raw * Q')
          = EuclideanDomain.gcdA P_raw Q_raw * (g_gcd * P') +
              EuclideanDomain.gcdB P_raw Q_raw * (g_gcd * Q') := by ring
        _ = P_raw * EuclideanDomain.gcdA P_raw Q_raw + Q_raw * EuclideanDomain.gcdB P_raw Q_raw := by
            rw [← hP', ← hQ']; ring
        _ = g_gcd := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hg_eq]
        _ = g_gcd * 1 := (mul_one _).symm
    obtain ⟨u, v, huv⟩ := hcop'
    refine ⟨Polynomial.C lcQ * u, Polynomial.C lcQ * v, ?_⟩
    rw [hP₀_eq, hQ₀_eq]
    calc Polynomial.C lcQ * u * (Polynomial.C lcQ⁻¹ * P') + Polynomial.C lcQ * v * (Polynomial.C lcQ⁻¹ * Q')
        = (Polynomial.C lcQ * Polynomial.C lcQ⁻¹) * (u * P' + v * Q') := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlcQ0, map_one, huv, mul_one]
  have hf_eq_PQ : systemMatrix (algebraMap (𝓞 K) K) num den 0 0 =
      algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ := by
    change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
      algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) = _
    rw [← hP_raw_eq, ← hQ_raw_eq, hP', hQ', hP₀_eq, hQ₀_eq, map_mul, map_mul, map_mul, map_mul]
    have hg0 : algebraMap K[X] (RatFunc K) g_gcd ≠ 0 := RatFunc.algebraMap_ne_zero hg_ne
    have hlc0 : algebraMap K[X] (RatFunc K) (Polynomial.C lcQ⁻¹) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlcQ0))
    rw [mul_div_mul_left _ _ hg0, mul_div_mul_left _ _ hlc0]
  obtain ⟨cP, P₁, hcP, hP₁⟩ := exists_integral_clear_poly P₀
  obtain ⟨cQ, Q₁, hcQ, hQ₁⟩ := exists_integral_clear_poly Q₀
  obtain ⟨c, hc_eq⟩ : ∃ n, n = cP * cQ := ⟨_, rfl⟩
  have hc : 0 < c := hc_eq ▸ Nat.mul_pos hcP hcQ
  obtain ⟨P_int, hP_int_eq⟩ : ∃ p, p = Polynomial.C (cQ : 𝓞 K) * P₁ := ⟨_, rfl⟩
  obtain ⟨Q_int, hQ_int_eq⟩ : ∃ q, q = Polynomial.C (cP : 𝓞 K) * Q₁ := ⟨_, rfl⟩
  have hP_int : P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀ := by
    rw [hP_int_eq, hc_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hP₁, Nat.cast_mul, map_mul]
    ring
  have hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀ := by
    rw [hQ_int_eq, hc_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hQ₁, Nat.cast_mul, map_mul]
    ring
  have hcross_int : P_int * den = Q_int * num 0 0 := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_mul, Polynomial.map_mul, hP_int, hQ_int, ← hP_raw_eq, ← hQ_raw_eq]
    have hPQ_raw : P₀ * Q_raw = Q₀ * P_raw := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, map_mul]
      have h1 := hf_eq_PQ
      change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
        algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) =
        algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ at h1
      rw [← hP_raw_eq, ← hQ_raw_eq] at h1
      have h2 := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ_raw0)
        (RatFunc.algebraMap_ne_zero hQ₀_ne)).mp h1
      linear_combination -h2
    calc Polynomial.C (c : K) * P₀ * Q_raw = Polynomial.C (c : K) * (P₀ * Q_raw) := by ring
      _ = Polynomial.C (c : K) * (Q₀ * P_raw) := by rw [hPQ_raw]
      _ = Polynomial.C (c : K) * Q₀ * P_raw := by ring
  obtain ⟨U₀, V₀, hUV₀⟩ := hcop₀
  obtain ⟨cU, U₁, hcU, hU₁⟩ := exists_integral_clear_poly U₀
  obtain ⟨cV, V₁, hcV, hV₁⟩ := exists_integral_clear_poly V₀
  obtain ⟨d_bez, hd_eq⟩ : ∃ n, n = c * cU * cV := ⟨_, rfl⟩
  have hd_bez : 0 < d_bez := hd_eq ▸ Nat.mul_pos (Nat.mul_pos hc hcU) hcV
  obtain ⟨U_int, hU_int_eq⟩ : ∃ p, p = Polynomial.C (cV : 𝓞 K) * U₁ := ⟨_, rfl⟩
  obtain ⟨V_int, hV_int_eq⟩ : ∃ q, q = Polynomial.C (cU : 𝓞 K) * V₁ := ⟨_, rfl⟩
  have hU_map : U_int.map (algebraMap (𝓞 K) K) = Polynomial.C (cV : K) * (Polynomial.C (cU : K) * U₀) := by
    rw [hU_int_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hU₁]
  have hV_map : V_int.map (algebraMap (𝓞 K) K) = Polynomial.C (cU : K) * (Polynomial.C (cV : K) * V₀) := by
    rw [hV_int_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hV₁]
  have hUV_int : U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K) := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU_map, hV_map,
      hP_int, hQ_int, Polynomial.map_C, map_natCast, hd_eq]
    simp only [Nat.cast_mul, Polynomial.C_eq_natCast, map_mul, map_natCast]
    calc (cV : K[X]) * ((cU : K[X]) * U₀) * ((c : K[X]) * P₀) +
          (cU : K[X]) * ((cV : K[X]) * V₀) * ((c : K[X]) * Q₀)
        = (c : K[X]) * (cU : K[X]) * (cV : K[X]) * (U₀ * P₀ + V₀ * Q₀) := by ring
      _ = (c : K[X]) * (cU : K[X]) * (cV : K[X]) := by rw [hUV₀, mul_one]
  have hP_int_ne : P_int ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hP_int
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))) hP₀_ne hP_int.symm
  have hQ_int_ne : Q_int ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hQ_int
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))) hQ₀_ne hQ_int.symm
  have hP_int_deg : P_int.natDegree = P₀.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_int
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))] at h1
    exact h1
  have hQ_int_deg : Q_int.natDegree = Q₀.natDegree := by
    have h1 := congrArg Polynomial.natDegree hQ_int
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))] at h1
    exact h1
  exact ⟨P₀, Q₀, c, P_int, Q_int, U_int, V_int, d_bez, hc, hd_bez, hQ₀_monic, hQ₀_ne, hP₀_ne,
    hP_int_ne, hQ_int_ne, hP_int_deg, hQ_int_deg, hP_int, hQ_int, hcross_int, hUV_int, hf_eq_PQ⟩


end PCurvatureLinearODE.Honda
#print axioms PCurvatureLinearODE.Honda.natDegree_lt_of_logDeriv
#print axioms PCurvatureLinearODE.Honda.squarefree_of_goodLog
#print axioms PCurvatureLinearODE.Honda.residue_rat_of_goodLog
#print axioms PCurvatureLinearODE.Honda.exists_reduced_integral_pair
