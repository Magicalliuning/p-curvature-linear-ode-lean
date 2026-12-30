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
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PCurvatureLinearODE.Honda
open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open NumberField.InfinitePlace NumberField.Units
open scoped Polynomial
lemma natDegree_map_of_lc_ne_zero {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {p : R[X]} (hlc : f p.leadingCoeff ≠ 0) :
    (p.map f).natDegree = p.natDegree :=
  le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc))

lemma coe_aeval_int {L : Type*} [Field L] [NumberField L]
    (α : 𝓞 L) (g : ℤ[X]) :
    ((Polynomial.aeval α g : 𝓞 L) : L) = Polynomial.aeval (α : L) g := by
  change algebraMap (𝓞 L) L (Polynomial.eval₂ (algebraMap ℤ (𝓞 L)) α g) =
    Polynomial.eval₂ (algebraMap ℤ L) (algebraMap (𝓞 L) L α) g
  rw [Polynomial.hom_eval₂]
  have hcomp : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L :=
    RingHom.ext_int _ _
  rw [hcomp]

/- ### Part 2: Ideal norm counting contradiction (no number field has two norm-p primes for a.e. p) -/

lemma not_dvd_prod_distinct_maximal {L : Type*} [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} (hQmax : Q.IsMaximal) (hQne : Q ≠ ⊥)
    {ι : Type*} (s : Finset ι) (P : ι → Ideal (𝓞 L)) (e : ι → ℕ)
    (hPmax : ∀ i ∈ s, (P i).IsMaximal) (hPne : ∀ i ∈ s, P i ≠ Q) :
    ¬ (Q ∣ ∏ i ∈ s, P i ^ e i) := by
  classical
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQne hQmax.isPrime
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    intro h
    rw [Ideal.dvd_iff_le] at h
    exact hQmax.ne_top (top_le_iff.mp h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hQprime.dvd_or_dvd hdvd with h1 | h2
    · have hQa : Q ∣ P a := hQprime.dvd_of_dvd_pow h1
      rw [Ideal.dvd_iff_le] at hQa
      have heq : P a = Q := (hPmax a (Finset.mem_insert_self a s)).eq_of_le hQmax.ne_top hQa
      exact hPne a (Finset.mem_insert_self a s) heq
    · exact ih (fun i hi => hPmax i (Finset.mem_insert_of_mem hi))
        (fun i hi => hPne i (Finset.mem_insert_of_mem hi)) h2

lemma pow_dvd_mul_iff_le_of_not_dvd {L : Type*} [Field L] [NumberField L]
    {Q J : Ideal (𝓞 L)} (hQne : Q ≠ ⊥) (hJ : ¬ Q ∣ J) (e k : ℕ) :
    Q ^ k ∣ Q ^ e * J ↔ k ≤ e := by
  constructor
  · intro hdvd
    by_contra hlt
    push Not at hlt
    have hk : k = e + (k - e) := by omega
    rw [hk, pow_add] at hdvd
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e (by simpa [Ideal.zero_eq_bot] using hQne)
    obtain ⟨C, hC⟩ := hdvd
    have hC' : Q ^ e * J = Q ^ e * (Q ^ (k - e) * C) := by rw [hC, mul_assoc]
    have hcancel : J = Q ^ (k - e) * C := mul_left_cancel₀ hQe0 hC'
    have hQdvdJ : Q ∣ J := by
      have h1 : Q ∣ Q ^ (k - e) := dvd_pow_self Q (by omega)
      exact dvd_trans h1 ⟨C, hcancel⟩
    exact hJ hQdvdJ
  · intro hle
    exact dvd_mul_of_dvd_left (pow_dvd_pow Q hle) J

lemma exists_prime_not_two_ideals_of_absNorm (L : Type*) [Field L] [NumberField L]
    (M : ℕ) (hM : 0 < M)
    (hsplit : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ∃ P₀ P₁ : Ideal (𝓞 L), P₀.IsMaximal ∧ P₁.IsMaximal ∧ P₀ ≠ P₁ ∧
        Ideal.absNorm P₀ = p ∧ Ideal.absNorm P₁ = p) : False := by
  classical
  let P₀ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ M then Classical.choose (hsplit p h.1 h.2) else ⊤
  let P₁ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ M then Classical.choose (Classical.choose_spec (hsplit p h.1 h.2)) else ⊤
  have hPspec : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (P₀ p).IsMaximal ∧ (P₁ p).IsMaximal ∧ P₀ p ≠ P₁ p ∧
        Ideal.absNorm (P₀ p) = p ∧ Ideal.absNorm (P₁ p) = p := by
    intro p hp hnd
    have h : p.Prime ∧ ¬ p ∣ M := ⟨hp, hnd⟩
    simpa only [P₀, P₁, dif_pos h] using
      Classical.choose_spec (Classical.choose_spec (hsplit p hp hnd))
  have hP₀_ne_bot : ∀ p : ℕ, p.Prime → ¬ p ∣ M → P₀ p ≠ ⊥ := by
    intro p hp hnd hbot
    have hn := (hPspec p hp hnd).2.2.2.1
    rw [hbot, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  have hP₁_ne_bot : ∀ p : ℕ, p.Prime → ¬ p ∣ M → P₁ p ≠ ⊥ := by
    intro p hp hnd hbot
    have hn := (hPspec p hp hnd).2.2.2.2
    rw [hbot, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  let Φ : ℕ × ℕ → Ideal (𝓞 L) := fun ab =>
    (∏ p ∈ ab.1.primeFactors, P₀ p ^ ab.1.factorization p) *
      (∏ q ∈ ab.2.primeFactors, P₁ q ^ ab.2.factorization q)
  have hΦ_norm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      Ideal.absNorm (Φ (a, b)) = a * b := by
    intro a b ha hb hca hcb
    dsimp only [Φ]
    rw [map_mul, map_prod, map_prod]
    have h1 : ∏ p ∈ a.primeFactors, Ideal.absNorm (P₀ p ^ a.factorization p) = a := by
      calc ∏ p ∈ a.primeFactors, Ideal.absNorm (P₀ p ^ a.factorization p)
          = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpa := Nat.dvd_of_mem_primeFactors hp
            have hnd : ¬ p ∣ M := fun hd => hpp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hd)
            rw [map_pow, (hPspec p hpp hnd).2.2.2.1]
        _ = a := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt ha)
    have h2 : ∏ q ∈ b.primeFactors, Ideal.absNorm (P₁ q ^ b.factorization q) = b := by
      calc ∏ q ∈ b.primeFactors, Ideal.absNorm (P₁ q ^ b.factorization q)
          = ∏ q ∈ b.primeFactors, q ^ b.factorization q := by
            refine Finset.prod_congr rfl fun q hq => ?_
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hqb := Nat.dvd_of_mem_primeFactors hq
            have hnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd hqb hd)
            rw [map_pow, (hPspec q hqp hnd).2.2.2.2]
        _ = b := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hb)
    rw [h1, h2]
  have hΦ_dvd₀ : ∀ (a b p k : ℕ), 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      p.Prime → ¬ p ∣ M →
      (P₀ p ^ k ∣ Φ (a, b) ↔ k ≤ a.factorization p) := by
    intro a b p k ha hb hca hcb hp hnd
    have hspec := hPspec p hp hnd
    have hP₀ne := hP₀_ne_bot p hp hnd
    have hnd_b : ¬ (P₀ p ∣ ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q) := by
      refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne b.primeFactors P₁ (fun q => b.factorization q) ?_ ?_
      · intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        exact (hPspec q hqp hqnd).2.1
      · intro q hq heq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        have hqeq : q = p := by
          have := congrArg Ideal.absNorm heq
          rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.1] at this
          exact this
        subst hqeq
        exact hspec.2.2.1 heq.symm
    by_cases hpa : p ∈ a.primeFactors
    · have hsplit_a : ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r =
          P₀ p ^ a.factorization p * ∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r :=
        (Finset.mul_prod_erase a.primeFactors _ hpa).symm
      have hnd_rest : ¬ (P₀ p ∣ ∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r) := by
        refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne _ P₀ _ ?_ ?_
        · intro r hr
          have hr' := Finset.mem_of_mem_erase hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') hd)
          exact (hPspec r hrp hrnd).1
        · intro r hr heq
          have hr' := Finset.mem_of_mem_erase hr
          have hrne := Finset.ne_of_mem_erase hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') hd)
          have hreq : r = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.1] at this
            exact this
          exact hrne hreq
      have hnd_J : ¬ (P₀ p ∣ (∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r) *
          (∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q)) := by
        intro hd
        have hP₀prime : Prime (P₀ p) := Ideal.prime_of_isPrime hP₀ne hspec.1.isPrime
        rcases hP₀prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_rest h1
        · exact hnd_b h2
      dsimp only [Φ]
      rw [hsplit_a, mul_assoc]
      exact pow_dvd_mul_iff_le_of_not_dvd hP₀ne hnd_J (a.factorization p) k
    · have hfac0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpa (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt ha⟩)
      have hnd_a : ¬ (P₀ p ∣ ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) := by
        refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne _ P₀ _ ?_ ?_
        · intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
          exact (hPspec r hrp hrnd).1
        · intro r hr heq
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
          have hreq : r = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.1] at this
            exact this
          exact hpa (hreq ▸ hr)
      have hnd_J : ¬ (P₀ p ∣ Φ (a, b)) := by
        intro hd
        have hP₀prime : Prime (P₀ p) := Ideal.prime_of_isPrime hP₀ne hspec.1.isPrime
        rcases hP₀prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_b h2
      rw [hfac0]
      simpa using pow_dvd_mul_iff_le_of_not_dvd hP₀ne hnd_J 0 k
  have hΦ_dvd₁ : ∀ (a b p k : ℕ), 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      p.Prime → ¬ p ∣ M →
      (P₁ p ^ k ∣ Φ (a, b) ↔ k ≤ b.factorization p) := by
    intro a b p k ha hb hca hcb hp hnd
    have hspec := hPspec p hp hnd
    have hP₁ne := hP₁_ne_bot p hp hnd
    have hnd_a : ¬ (P₁ p ∣ ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) := by
      refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne a.primeFactors P₀ (fun r => a.factorization r) ?_ ?_
      · intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        exact (hPspec r hrp hrnd).1
      · intro r hr heq
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        have hreq : r = p := by
          have := congrArg Ideal.absNorm heq
          rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.2] at this
          exact this
        subst hreq
        exact hspec.2.2.1 heq
    by_cases hpb : p ∈ b.primeFactors
    · have hsplit_b : ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q =
          P₁ p ^ b.factorization p * ∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q :=
        (Finset.mul_prod_erase b.primeFactors _ hpb).symm
      have hnd_rest : ¬ (P₁ p ∣ ∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q) := by
        refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne _ P₁ _ ?_ ?_
        · intro q hq
          have hq' := Finset.mem_of_mem_erase hq
          have hqp := Nat.prime_of_mem_primeFactors hq'
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq') hd)
          exact (hPspec q hqp hqnd).2.1
        · intro q hq heq
          have hq' := Finset.mem_of_mem_erase hq
          have hqne := Finset.ne_of_mem_erase hq
          have hqp := Nat.prime_of_mem_primeFactors hq'
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq') hd)
          have hqeq : q = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.2] at this
            exact this
          exact hqne hqeq
      have hnd_J : ¬ (P₁ p ∣ (∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) *
          (∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q)) := by
        intro hd
        have hP₁prime : Prime (P₁ p) := Ideal.prime_of_isPrime hP₁ne hspec.2.1.isPrime
        rcases hP₁prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_rest h2
      have hrearr : Φ (a, b) = P₁ p ^ b.factorization p *
          ((∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) *
            (∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q)) := by
        dsimp only [Φ]
        rw [hsplit_b]
        ring
      rw [hrearr]
      exact pow_dvd_mul_iff_le_of_not_dvd hP₁ne hnd_J (b.factorization p) k
    · have hfac0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpb (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt hb⟩)
      have hnd_b : ¬ (P₁ p ∣ ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q) := by
        refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne _ P₁ _ ?_ ?_
        · intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
          exact (hPspec q hqp hqnd).2.1
        · intro q hq heq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
          have hqeq : q = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.2] at this
            exact this
          exact hpb (hqeq ▸ hq)
      have hnd_J : ¬ (P₁ p ∣ Φ (a, b)) := by
        intro hd
        have hP₁prime : Prime (P₁ p) := Ideal.prime_of_isPrime hP₁ne hspec.2.1.isPrime
        rcases hP₁prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_b h2
      rw [hfac0]
      simpa using pow_dvd_mul_iff_le_of_not_dvd hP₁ne hnd_J 0 k
  have hΦ_inj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      Nat.Coprime a₁ M → Nat.Coprime b₁ M → Nat.Coprime a₂ M → Nat.Coprime b₂ M →
      Φ (a₁, b₁) = Φ (a₂, b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hca₁ hcb₁ hca₂ hcb₂ heq
    have ha_fac : a₁.factorization = a₂.factorization := by
      ext p
      by_cases hp : p.Prime
      · by_cases hnd : p ∣ M
        · have h1 : ¬ p ∣ a₁ := fun hd => hp.not_dvd_one (hca₁.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          have h2 : ¬ p ∣ a₂ := fun hd => hp.not_dvd_one (hca₂.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
        · have hle1 : a₁.factorization p ≤ a₂.factorization p := by
            rw [← hΦ_dvd₀ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd, ← heq,
              hΦ_dvd₀ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd]
          have hle2 : a₂.factorization p ≤ a₁.factorization p := by
            rw [← hΦ_dvd₀ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd, heq,
              hΦ_dvd₀ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd]
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    have hb_fac : b₁.factorization = b₂.factorization := by
      ext p
      by_cases hp : p.Prime
      · by_cases hnd : p ∣ M
        · have h1 : ¬ p ∣ b₁ := fun hd => hp.not_dvd_one (hcb₁.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          have h2 : ¬ p ∣ b₂ := fun hd => hp.not_dvd_one (hcb₂.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
        · have hle1 : b₁.factorization p ≤ b₂.factorization p := by
            rw [← hΦ_dvd₁ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd, ← heq,
              hΦ_dvd₁ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd]
          have hle2 : b₂.factorization p ≤ b₁.factorization p := by
            rw [← hΦ_dvd₁ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd, heq,
              hΦ_dvd₁ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd]
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    exact ⟨Nat.eq_of_factorization_eq (Nat.ne_of_gt ha₁) (Nat.ne_of_gt ha₂)
        (fun p => congrFun (congrArg DFunLike.coe ha_fac) p),
      Nat.eq_of_factorization_eq (Nat.ne_of_gt hb₁) (Nat.ne_of_gt hb₂)
        (fun p => congrFun (congrArg DFunLike.coe hb_fac) p)⟩
  have hlim := NumberField.Ideal.tendsto_norm_le_div_atTop L
  set C : ℝ := (2 ^ nrRealPlaces L * (2 * Real.pi) ^ nrComplexPlaces L * regulator L * classNumber L) /
      (torsionOrder L * Real.sqrt |discr L|)
  have hev : ∀ᶠ s : ℝ in atTop,
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s < C + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_ex : ∃ K : ℕ, (M : ℝ) ^ 2 * (C + 2) < ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have h1 := hharm.eventually (Filter.eventually_gt_atTop ((M : ℝ) ^ 2 * (C + 2)))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨K, hK⟩ := h1
    refine ⟨K, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hK K le_rfl
  obtain ⟨K, hK⟩ := hK_ex
  let N : ℕ := max (Nat.ceil (max N₀ 1)) (K + 1)
  have hN_ge_N₀ : N₀ ≤ (N : ℝ) := by
    calc N₀ ≤ max N₀ 1 := le_max_left _ _
      _ ≤ (Nat.ceil (max N₀ 1) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ (N : ℝ) := by
      calc (1 : ℝ) ≤ max N₀ 1 := le_max_right _ _
        _ ≤ (Nat.ceil (max N₀ 1) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  have hK_lt_N : (K : ℝ) < (N : ℝ) := by
    have : K + 1 ≤ N := le_max_right _ _
    exact_mod_cast (by omega : K < N)
  have hupper : (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} : ℝ) / (N : ℝ) < C + 1 :=
    hN₀ (N : ℝ) hN_ge_N₀
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range K).sigma (fun j => Finset.range (N / ((j * M + 1) * M)))
  have hS_card : S.card = ∑ j ∈ Finset.range K, (N / ((j * M + 1) * M)) := by
    simp [S, Finset.card_sigma]
  have hcop_step : ∀ t : ℕ, Nat.Coprime (t * M + 1) M := by
    intro t
    have h1 : Nat.Coprime 1 M := Nat.coprime_one_left M
    simpa [Nat.add_comm] using h1.add_mul_left_left t
  have hmem : ∀ p ∈ S, (Ideal.absNorm (Φ (p.1 * M + 1, p.2 * M + 1)) : ℝ) ≤ (N : ℝ) := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    rw [hΦ_norm (p.1 * M + 1) (p.2 * M + 1) (Nat.succ_pos _) (Nat.succ_pos _)
      (hcop_step p.1) (hcop_step p.2)]
    have h1 : (p.2 + 1) ≤ N / ((p.1 * M + 1) * M) := hp.2
    have h2 : (p.2 + 1) * ((p.1 * M + 1) * M) ≤ N :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos _) hM)).mp h1
    have h3 : p.2 * M + 1 ≤ (p.2 + 1) * M := by nlinarith
    have h4 : (p.1 * M + 1) * (p.2 * M + 1) ≤ N := by
      calc (p.1 * M + 1) * (p.2 * M + 1)
          ≤ (p.1 * M + 1) * ((p.2 + 1) * M) := Nat.mul_le_mul_left _ h3
        _ = (p.2 + 1) * ((p.1 * M + 1) * M) := by ring
        _ ≤ N := h2
    exact_mod_cast h4
  let f : {p // p ∈ S} → {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} :=
    fun p => ⟨Φ (p.1.1 * M + 1, p.1.2 * M + 1), hmem p.1 p.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨j₁, k₁⟩, h₁⟩ ⟨⟨j₂, k₂⟩, h₂⟩ heq
    have hΦeq : Φ (j₁ * M + 1, k₁ * M + 1) = Φ (j₂ * M + 1, k₂ * M + 1) :=
      congrArg Subtype.val heq
    obtain ⟨ha, hb⟩ := hΦ_inj (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
      (hcop_step j₁) (hcop_step k₁) (hcop_step j₂) (hcop_step k₂) hΦeq
    have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hM (by omega)
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hM (by omega)
    exact Subtype.ext (Sigma.ext hj (heq_of_eq hk))
  have hfin_tgt : Finite {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    have hfinN : Finite {I : Ideal (𝓞 L) // Ideal.absNorm I ≤ N} :=
      Ideal.finite_setOfPred_absNorm_le (S := 𝓞 L) N
    have heqset : {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} ≃
        {I : Ideal (𝓞 L) // Ideal.absNorm I ≤ N} :=
      Equiv.subtypeEquivRight (fun I => by exact_mod_cast Iff.rfl)
    exact Finite.of_equiv _ heqset.symm
  have hcard_le : S.card ≤ Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    have h1 := @Nat.card_le_card_of_injective _ _ hfin_tgt f hf_inj
    simpa [Nat.card_coe_set_eq] using h1
  have hlower : C + 1 < (S.card : ℝ) / (N : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    have hsum_ge : ∑ j ∈ Finset.range K, ((N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) - 1) ≤
        ∑ j ∈ Finset.range K, ((N / ((j * M + 1) * M) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hdpos_nat : 0 < (j * M + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
      have hdpos : (0 : ℝ) < (((j * M + 1) * M : ℕ) : ℝ) := Nat.cast_pos.mpr hdpos_nat
      have hdiv_nat : N < (N / ((j * M + 1) * M) + 1) * ((j * M + 1) * M) := by
        have := Nat.lt_div_mul_add (a := N) hdpos_nat
        linarith
      have hdiv : (N : ℝ) < (((N / ((j * M + 1) * M) : ℕ) : ℝ) + 1) * (((j * M + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast hdiv_nat
      have hdiv2 : (N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) <
          ((N / ((j * M + 1) * M) : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hdiv
      linarith
    have hsum_eq : ∑ j ∈ Finset.range K, ((N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) - 1) =
        (N : ℝ) * (∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ)) - (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm_ge : ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) / (M : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : j * M + 1 ≤ (j + 1) * M := by nlinarith
      have h2 : (j * M + 1) * M ≤ (j + 1) * M * M := Nat.mul_le_mul_right M h1
      have hpos1 : (0 : ℝ) < (((j * M + 1) * M : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) hM)
      have hle_r : (((j * M + 1) * M : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 := by
        have : (((j * M + 1) * M : ℕ) : ℝ) ≤ (((j + 1) * M * M : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast at this ⊢
        linarith
      rw [div_div]
      exact one_div_le_one_div_of_le hpos1 hle_r
    have hdiv_ge : C + 2 < ∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) := by
      have h1 : C + 2 < (∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) / (M : ℝ) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hMpos)]
        linarith
      rw [Finset.sum_div] at h1
      exact lt_of_lt_of_le h1 hterm_ge
    have hKN : (K : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hK_lt_N
    have hstep1 : (∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ)) - (K : ℝ) / (N : ℝ) ≤
        (∑ j ∈ Finset.range K, ((N / ((j * M + 1) * M) : ℕ) : ℝ)) / (N : ℝ) := by
      have h2 := div_le_div_of_nonneg_right hsum_ge (le_of_lt hN_pos)
      rw [hsum_eq, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)] at h2
      exact h2
    linarith
  have hcard_r : (S.card : ℝ) / (N : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (le_of_lt hN_pos)
  linarith


end PCurvatureLinearODE.Honda
#print axioms PCurvatureLinearODE.Honda.exists_prime_not_two_ideals_of_absNorm
