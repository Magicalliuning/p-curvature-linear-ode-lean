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
import PCurvatureLinearODE.HondaCounting
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace PCurvatureLinearODE.Honda
open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open NumberField.InfinitePlace NumberField.Units
open scoped Polynomial
/- ### Part 3: Rationality criterion for an algebraic integer reducing to 𝔽_p at a.e. prime -/

lemma finite_primes_containing {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
  have hsp : Ideal.span ({x} : Set (𝓞 K)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  refine (Ideal.finite_factors hsp).subset fun v hv => ?_
  change v.asIdeal ∣ Ideal.span {x}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

lemma eventually_not_mem_prime {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : x ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, x ∉ v.asIdeal := by
  rw [Filter.eventually_cofinite]
  simpa using finite_primes_containing hx

lemma exists_nat_mul_isIntegral {E : Type*} [Field E] [NumberField E] (r : E) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * r) := by
  classical
  let p : ℚ[X] := minpoly ℚ r
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral r)
  have hp_aeval : Polynomial.aeval r p = 0 := minpoly.aeval ℚ r
  let d : ℕ := p.natDegree
  let m : ℕ := ∏ k ∈ p.support, (p.coeff k).den
  have hm : 0 < m := Finset.prod_pos fun k _ => (p.coeff k).pos
  refine ⟨m, hm, ?_⟩
  let g : ℤ[X] := Polynomial.X ^ d + ∑ k ∈ Finset.range d,
    Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))
  refine ⟨g, ?_, ?_⟩
  · -- g is monic of degree d
    rw [Polynomial.Monic]
    have hsum_deg : (∑ k ∈ Finset.range d,
        Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).natDegree < d ∨
        (∑ k ∈ Finset.range d,
          Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))) = 0 := by
      have aux : ∀ s : Finset ℕ, (∀ k ∈ s, k < d) →
          (∑ k ∈ s, Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).natDegree < d ∨
          (∑ k ∈ s, Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))) = 0 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact Or.inr (by simp)
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 : (Polynomial.monomial a ((p.coeff a).num * ((m ^ (d - a) / (p.coeff a).den : ℕ) : ℤ))).natDegree < d :=
            lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) (hs a (Finset.mem_insert_self a s))
          rcases ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) with h2 | h2
          · exact Or.inl (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2))
          · rw [h2, add_zero]; exact Or.inl h1
      exact aux (Finset.range d) (fun k hk => Finset.mem_range.mp hk)
    rcases hsum_deg with hlt | h0
    · have hlt_deg : (∑ k ∈ Finset.range d,
          Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).degree <
          (Polynomial.X ^ d : ℤ[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
      rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt_deg]
      simp
    · rw [show g = Polynomial.X ^ d + 0 from by dsimp only [g]; rw [h0], add_zero]
      simp
  · -- g(m * r) = m^d * p(r) = 0
    have hcoeff : ∀ k ∈ Finset.range d,
        (((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ) : ℤ) : E) =
          (m : E) ^ (d - k) * ((p.coeff k : ℚ) : E) := by
      intro k hk
      have hklt : k < d := Finset.mem_range.mp hk
      by_cases hmem : k ∈ p.support
      · have hdvd1 : (p.coeff k).den ∣ m := Finset.dvd_prod_of_mem _ hmem
        have hdvd : (p.coeff k).den ∣ m ^ (d - k) :=
          dvd_trans hdvd1 (dvd_pow_self m (by omega))
        have hq : ((p.coeff k).num : ℚ) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) =
            (m : ℚ) ^ (d - k) * p.coeff k := by
          have hmul : ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) =
              (m : ℚ) ^ (d - k) := by
            have := Nat.div_mul_cancel hdvd
            exact_mod_cast this
          calc ((p.coeff k).num : ℚ) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ)
              = (p.coeff k * ((p.coeff k).den : ℚ)) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) := by
                rw [Rat.mul_den_eq_num]
            _ = p.coeff k * (((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
            _ = (m : ℚ) ^ (d - k) * p.coeff k := by rw [hmul]; ring
        have hE := congrArg (algebraMap ℚ E) hq
        simp only [map_mul, map_pow, map_intCast, map_natCast, Rat.cast_natCast] at hE
        rw [Int.cast_mul, Int.cast_natCast]
        exact hE
      · have hk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hmem
        simp [hk0]
    have hp_split : (Polynomial.aeval r p : E) =
        r ^ d + ∑ k ∈ Finset.range d, ((p.coeff k : ℚ) : E) * r ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range (f := algebraMap ℚ E) (x := r),
        Finset.sum_range_succ, add_comm]
      congr 1
      change algebraMap ℚ E (p.coeff d) * r ^ d = r ^ d
      rw [show p.coeff d = 1 from hp_monic.leadingCoeff, map_one, one_mul]
    have hg_eval : Polynomial.eval₂ (Int.castRingHom E) ((m : E) * r) g =
        (m : E) ^ d * Polynomial.aeval r p := by
      dsimp only [g]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
        hp_split, mul_add, mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < d := Finset.mem_range.mp hk
      rw [Polynomial.eval₂_monomial]
      change (((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ) : ℤ) : E) * ((m : E) * r) ^ k = _
      rw [hcoeff k hk, mul_pow]
      have hpow : (m : E) ^ (d - k) * (m : E) ^ k = (m : E) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hklt)]
      calc (m : E) ^ (d - k) * ((p.coeff k : ℚ) : E) * ((m : E) ^ k * r ^ k)
          = ((m : E) ^ (d - k) * (m : E) ^ k) * (((p.coeff k : ℚ) : E) * r ^ k) := by ring
        _ = (m : E) ^ d * (((p.coeff k : ℚ) : E) * r ^ k) := by rw [hpow]
    simpa [Polynomial.aeval_def, hp_aeval] using hg_eval

lemma exists_conductor_nat {L : Type*} [Field L] [NumberField L]
    (α : 𝓞 L) (hgen : ∀ z : L, ∃ p : ℚ[X], Polynomial.aeval (α : L) p = z) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N : 𝓞 L) * y := by
  classical
  let B := NumberField.RingOfIntegers.basis L
  have hbasis_ex : ∀ i, ∃ (n : ℕ) (g : ℤ[X]), 0 < n ∧ Polynomial.aeval α g = (n : 𝓞 L) * B i := by
    intro i
    obtain ⟨p, hp⟩ := hgen ((B i : 𝓞 L) : L)
    let n : ℕ := ∏ k ∈ p.support, (p.coeff k).den
    have hn : 0 < n := Finset.prod_pos fun k _ => (p.coeff k).pos
    let g : ℤ[X] := ∑ k ∈ p.support,
      Polynomial.monomial k ((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ))
    refine ⟨n, g, hn, ?_⟩
    apply Subtype.ext
    have hcoeff : ∀ k ∈ p.support,
        (((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ) : ℤ) : L) =
          (n : L) * ((p.coeff k : ℚ) : L) := by
      intro k hk
      have hdvd : (p.coeff k).den ∣ n := Finset.dvd_prod_of_mem _ hk
      have hq : ((p.coeff k).num : ℚ) * ((n / (p.coeff k).den : ℕ) : ℚ) =
          (n : ℚ) * p.coeff k := by
        have hmul : ((n / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc ((p.coeff k).num : ℚ) * ((n / (p.coeff k).den : ℕ) : ℚ)
            = (p.coeff k * ((p.coeff k).den : ℚ)) * ((n / (p.coeff k).den : ℕ) : ℚ) := by
              rw [Rat.mul_den_eq_num]
          _ = p.coeff k * (((n / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
          _ = (n : ℚ) * p.coeff k := by rw [hmul]; ring
      have hL := congrArg (algebraMap ℚ L) hq
      simp only [map_mul, map_intCast, map_natCast, Rat.cast_natCast] at hL
      rw [Int.cast_mul, Int.cast_natCast]
      exact hL
    change ((Polynomial.aeval α g : 𝓞 L) : L) = (((n : 𝓞 L) * B i : 𝓞 L) : L)
    rw [coe_aeval_int α g]
    have hval_rhs : (((n : 𝓞 L) * B i : 𝓞 L) : L) = (n : L) * ((B i : 𝓞 L) : L) := by simp
    rw [hval_rhs, ← hp]
    calc (Polynomial.aeval (α : L)) g
        = ∑ k ∈ p.support, (((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ) : ℤ) : L) * (α : L) ^ k := by
          simp [g, map_sum, Polynomial.aeval_monomial]
      _ = ∑ k ∈ p.support, (n : L) * ((p.coeff k : ℚ) : L) * (α : L) ^ k := by
          refine Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
      _ = (n : L) * ∑ k ∈ p.support, ((p.coeff k : ℚ) : L) * (α : L) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (n : L) * (Polynomial.aeval (α : L)) p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; rfl
  let n_i : _ → ℕ := fun i => Classical.choose (hbasis_ex i)
  let g_i : _ → ℤ[X] := fun i => Classical.choose (Classical.choose_spec (hbasis_ex i))
  have hspec_i : ∀ i, 0 < n_i i ∧ Polynomial.aeval α (g_i i) = (n_i i : 𝓞 L) * B i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hbasis_ex i))
  let N : ℕ := ∏ i, n_i i
  have hN : 0 < N := Finset.prod_pos fun i _ => (hspec_i i).1
  refine ⟨N, hN, fun y => ?_⟩
  let c := B.repr y
  let g : ℤ[X] := ∑ i, Polynomial.C (c i * ((N / n_i i : ℕ) : ℤ)) * g_i i
  refine ⟨g, ?_⟩
  have hy : y = ∑ i, c i • B i := (B.sum_repr y).symm
  have hterm : ∀ i, Polynomial.aeval α (Polynomial.C (c i * ((N / n_i i : ℕ) : ℤ)) * g_i i) =
      (N : 𝓞 L) * (c i • B i) := by
    intro i
    rw [map_mul, Polynomial.aeval_C, (hspec_i i).2]
    have hdvd : n_i i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hNmul : (N / n_i i : ℕ) * n_i i = N := Nat.div_mul_cancel hdvd
    have hNcast : ((N / n_i i : ℕ) : 𝓞 L) * (n_i i : 𝓞 L) = (N : 𝓞 L) := by exact_mod_cast hNmul
    rw [zsmul_eq_mul]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    calc (c i : 𝓞 L) * ((N / n_i i : ℕ) : 𝓞 L) * ((n_i i : 𝓞 L) * B i)
        = (((N / n_i i : ℕ) : 𝓞 L) * (n_i i : 𝓞 L)) * ((c i : 𝓞 L) * B i) := by ring
      _ = (N : 𝓞 L) * ((c i : 𝓞 L) * B i) := by rw [hNcast]
  simp only [g, map_sum]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← hy]

lemma clear_rat_poly (P : ℚ[X]) (M : ℕ) (hM : ∀ k ∈ P.support, (P.coeff k).den ∣ M) :
    ∃ Q : ℤ[X], Q.map (algebraMap ℤ ℚ) = Polynomial.C (M : ℚ) * P := by
  refine ⟨∑ k ∈ P.support, Polynomial.monomial k ((P.coeff k).num * ((M / (P.coeff k).den : ℕ) : ℤ)), ?_⟩
  rw [Polynomial.map_sum]
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial, ↓reduceIte,
        eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd := hM k hk
      have hmul : ((M / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc ((P.coeff k).num : ℚ) * ((M / (P.coeff k).den : ℕ) : ℚ)
          = (P.coeff k * ((P.coeff k).den : ℚ)) * ((M / (P.coeff k).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
        _ = (M : ℚ) * P.coeff k := by rw [mul_assoc, mul_comm ((P.coeff k).den : ℚ), hmul]; ring
    · intro j _ hjk
      simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]
    · intro hnk; exact absurd hk hnk
  · have hk0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hk0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]

lemma extend_ringHom_from_conductor {L : Type} [Field L] [NumberField L]
    (α : 𝓞 L) (f : ℤ[X])
    (hf_min : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g)
    (N_ind : ℕ) (hN_ind : ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N_ind : 𝓞 L) * y)
    {p : ℕ} [Fact p.Prime] (hndN : ¬ p ∣ N_ind)
    (F : Type) [Field F] [Algebra (ZMod p) F] (a : F)
    (ha : Polynomial.aeval a (f.map (Int.castRingHom (ZMod p))) = 0) :
    ∃ ψ : 𝓞 L →+* F, ψ α = a ∧ ∀ n : ℤ, ψ (n : 𝓞 L) = (n : F) := by
  classical
  have hN_ne : (N_ind : ZMod p) ≠ 0 := fun h0 => hndN ((ZMod.natCast_eq_zero_iff N_ind p).mp h0)
  have hN_F : (N_ind : F) ≠ 0 := by
    have : (N_ind : F) = algebraMap (ZMod p) F (N_ind : ZMod p) := by simp
    rw [this]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hN_ne
  let evalF : ℤ[X] →+* F :=
    (Polynomial.aeval a).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hevalF_well : ∀ g₁ g₂ : ℤ[X], Polynomial.aeval α g₁ = Polynomial.aeval α g₂ →
      evalF g₁ = evalF g₂ := by
    intro g₁ g₂ hg
    have hdiff0 : Polynomial.aeval (α : L) (g₁ - g₂) = 0 := by
      have hsub : Polynomial.aeval α (g₁ - g₂) = 0 := by rw [map_sub, hg, sub_self]
      rw [← coe_aeval_int α (g₁ - g₂), hsub]
      rfl
    obtain ⟨h, hh⟩ := hf_min (g₁ - g₂) hdiff0
    have hmap := congrArg evalF hh
    rw [map_sub, map_mul] at hmap
    have hf0 : evalF f = 0 := ha
    rw [hf0, zero_mul] at hmap
    exact sub_eq_zero.mp hmap
  let g_of : 𝓞 L → ℤ[X] := fun y => Classical.choose (hN_ind y)
  have hg_of : ∀ y : 𝓞 L, Polynomial.aeval α (g_of y) = (N_ind : 𝓞 L) * y :=
    fun y => Classical.choose_spec (hN_ind y)
  let ψfun : 𝓞 L → F := fun y => (N_ind : F)⁻¹ * evalF (g_of y)
  have hψ_eval : ∀ (y : 𝓞 L) (g : ℤ[X]), Polynomial.aeval α g = (N_ind : 𝓞 L) * y →
      ψfun y = (N_ind : F)⁻¹ * evalF g := by
    intro y g hg
    dsimp only [ψfun]
    rw [hevalF_well (g_of y) g ((hg_of y).trans hg.symm)]
  let ψ : 𝓞 L →+* F :=
    { toFun := ψfun
      map_one' := by
        rw [hψ_eval 1 (Polynomial.C (N_ind : ℤ)) (by simp)]
        simp [evalF, inv_mul_cancel₀ hN_F]
      map_zero' := by
        rw [hψ_eval 0 0 (by simp)]
        simp [evalF]
      map_add' := fun y₁ y₂ => by
        rw [hψ_eval (y₁ + y₂) (g_of y₁ + g_of y₂) (by rw [map_add, hg_of, hg_of, mul_add])]
        simp only [ψfun, map_add, mul_add]
      map_mul' := fun y₁ y₂ => by
        have hmul : Polynomial.aeval α (Polynomial.C (N_ind : ℤ) * g_of (y₁ * y₂)) =
            Polynomial.aeval α (g_of y₁ * g_of y₂) := by
          rw [map_mul, Polynomial.aeval_C, map_mul, hg_of, hg_of, hg_of]
          simp only [eq_intCast, Int.cast_natCast]
          ring
        have heq := hevalF_well _ _ hmul
        simp only [map_mul] at heq
        have hC : evalF (Polynomial.C (N_ind : ℤ)) = (N_ind : F) := by simp [evalF]
        rw [hC] at heq
        dsimp only [ψfun]
        field_simp [hN_F]
        linear_combination heq }
  refine ⟨ψ, ?_, fun n => map_intCast ψ n⟩
  change ψfun α = a
  rw [hψ_eval α (Polynomial.C (N_ind : ℤ) * Polynomial.X) (by simp)]
  simp [evalF, inv_mul_cancel_left₀ hN_F]

lemma two_ideals_of_split_roots {L E : Type} [Field L] [NumberField L]
    [Field E] [NumberField E] (α : 𝓞 L) (x : 𝓞 E) (ι : L →ₐ[ℚ] E)
    (hι_α : ι (α : L) = (x : E)) (f U V : ℤ[X]) (hf_monic : f.Monic) (hf_deg2 : 2 ≤ f.natDegree)
    (hf_minL : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g)
    (N_ind D : ℕ) (hUV : U * f + V * f.derivative = Polynomial.C (D : ℤ))
    (hN_ind : ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N_ind : 𝓞 L) * y)
    (S_bad : Finset (HeightOneSpectrum (𝓞 E)))
    (hS_bad : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S_bad →
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal))
    (p : ℕ) (hp : p.Prime)
    (hndM : ¬ p ∣ N_ind * D * ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal) :
    ∃ P₀ P₁ : Ideal (𝓞 L), P₀.IsMaximal ∧ P₁.IsMaximal ∧ P₀ ≠ P₁ ∧
      Ideal.absNorm P₀ = p ∧ Ideal.absNorm P₁ = p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let ι_int : 𝓞 L →+* 𝓞 E :=
    { toFun := fun y => ⟨ι (y : L), IsIntegral.map (ι.restrictScalars ℤ) y.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  have hι_int_α : ι_int α = x := Subtype.ext hι_α
  letI : Algebra (𝓞 L) (𝓞 E) := RingHom.toAlgebra ι_int
  have hIsInt : Algebra.IsIntegral (𝓞 L) (𝓞 E) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨q, hq, hqe⟩ := y.2
    refine ⟨q.map (algebraMap ℤ (𝓞 L)), hq.map _, ?_⟩
    apply Subtype.ext
    change ((Polynomial.aeval y (q.map (algebraMap ℤ (𝓞 L))) : 𝓞 E) : E) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (𝓞 L) (𝓞 E)).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ (𝓞 E) :=
      RingHom.ext_int _ _
    rw [hcomp]
    change algebraMap (𝓞 E) E (Polynomial.eval₂ (algebraMap ℤ (𝓞 E)) y q) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp2 : (algebraMap (𝓞 E) E).comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ E :=
      RingHom.ext_int _ _
    rw [hcomp2]
    exact hqe
  have hndN : ¬ p ∣ N_ind := fun hd => hndM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd D) _)
  have hndD : ¬ p ∣ D := fun hd => hndM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd N_ind) _)
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hfp_monic : fp.Monic := hf_monic.map _
  have hfp_deg : fp.natDegree = f.natDegree := hf_monic.natDegree_map _
  have hfp_sep : IsCoprime fp fp.derivative := by
    have hD_ne : (D : ZMod p) ≠ 0 := fun h0 => hndD ((ZMod.natCast_eq_zero_iff D p).mp h0)
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hUV
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C] at hmap
    refine ⟨Polynomial.C (D : ZMod p)⁻¹ * U.map (Int.castRingHom (ZMod p)),
      Polynomial.C (D : ZMod p)⁻¹ * V.map (Int.castRingHom (ZMod p)), ?_⟩
    calc Polynomial.C (D : ZMod p)⁻¹ * U.map (Int.castRingHom (ZMod p)) * fp +
          Polynomial.C (D : ZMod p)⁻¹ * V.map (Int.castRingHom (ZMod p)) * fp.derivative
        = Polynomial.C (D : ZMod p)⁻¹ *
            (U.map (Int.castRingHom (ZMod p)) * fp +
              V.map (Int.castRingHom (ZMod p)) * fp.derivative) := by ring
      _ = Polynomial.C (D : ZMod p)⁻¹ * Polynomial.C (D : ZMod p) := by rw [hmap]; simp
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_ne, map_one]
  have hfac_deg1 : ∀ g : (ZMod p)[X], Irreducible g → g ∣ fp → g.natDegree = 1 := by
    intro g hg hdvd
    letI : Fact (Irreducible g) := ⟨hg⟩
    let F : Type := AdjoinRoot g
    have hroot_fp : Polynomial.aeval (AdjoinRoot.root g) fp = 0 := by
      obtain ⟨h, hh⟩ := hdvd
      rw [hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    obtain ⟨ψ, hψα, hψZ⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
      F (AdjoinRoot.root g) hroot_fp
    let P : Ideal (𝓞 L) := RingHom.ker ψ
    have hPprime : P.IsPrime := RingHom.ker_isPrime ψ
    have hpP : (p : 𝓞 L) ∈ P := by
      change ψ (p : 𝓞 L) = 0
      rw [show (p : 𝓞 L) = ((p : ℤ) : 𝓞 L) from (Int.cast_natCast p).symm, hψZ p, Int.cast_natCast,
        show (p : F) = algebraMap (ZMod p) F (p : ZMod p) from (map_natCast (algebraMap (ZMod p) F) p).symm,
        ZMod.natCast_self, map_zero]
    have hPne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hpP
      have hp0 : (p : L) = 0 := congrArg Subtype.val hpP
      exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
    haveI : Algebra.IsIntegral (𝓞 L) (𝓞 E) := hIsInt
    haveI : P.IsPrime := hPprime
    obtain ⟨Q, hQprime, hQover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E) P (by
        intro a ha
        rw [RingHom.mem_ker] at ha
        have haE : ι (a : L) = 0 := congrArg Subtype.val ha
        have haL : (a : L) = 0 := ι.injective (haE.trans (map_zero ι).symm)
        have ha0 : a = 0 := Subtype.ext haL
        rw [ha0]
        exact P.zero_mem)
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have : (p : 𝓞 L) ∈ Q.comap (algebraMap (𝓞 L) (𝓞 E)) := by change (p : 𝓞 L) ∈ Q.under (𝓞 L); rwa [hQover]
      rw [Ideal.mem_comap, hbot, Ideal.mem_bot] at this
      have hpE0 : (p : 𝓞 E) = 0 := by simpa using this
      have hp0 : (p : E) = 0 := congrArg Subtype.val hpE0
      exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
    let vE : HeightOneSpectrum (𝓞 E) := ⟨Q, hQprime, hQne⟩
    have hvE_not_bad : vE ∉ S_bad := by
      intro hmem
      have hpQ : (p : 𝓞 E) ∈ vE.asIdeal := by
        have h1 : (p : 𝓞 L) ∈ Q.comap (algebraMap (𝓞 L) (𝓞 E)) := by change (p : 𝓞 L) ∈ Q.under (𝓞 L); rwa [hQover]
        simpa [vE] using h1
      have hp_dvd_norm : p ∣ Ideal.absNorm vE.asIdeal := by
        have hmaxE : vE.asIdeal.IsMaximal := vE.isMaximal
        letI : Field (𝓞 E ⧸ vE.asIdeal) := Ideal.Quotient.field vE.asIdeal
        have h0 : (p : 𝓞 E ⧸ vE.asIdeal) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk vE.asIdeal)]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hpQ
        have hchar : ringChar (𝓞 E ⧸ vE.asIdeal) = p :=
          ((Nat.dvd_prime hp).mp (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
        have hnorm0 : (Ideal.absNorm vE.asIdeal : 𝓞 E ⧸ vE.asIdeal) = 0 := by
          have := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.absNorm_mem vE.asIdeal)
          simpa using this
        rw [← hchar]
        exact ringChar.dvd hnorm0
      exact hndM (dvd_mul_of_dvd_right (dvd_trans hp_dvd_norm
        (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 E) => Ideal.absNorm u.asIdeal) hmem)) _)
    obtain ⟨n, hn⟩ := hS_bad vE hvE_not_bad
    have hdiff_Q : algebraMap (𝓞 L) (𝓞 E) (α - (n : 𝓞 L)) ∈ Q := by
      change ι_int (α - (n : 𝓞 L)) ∈ Q
      rw [map_sub, hι_int_α, map_intCast]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, map_intCast, hn, sub_self])
    have hdiff_P : α - (n : 𝓞 L) ∈ P := by
      rw [← hQover]
      exact hdiff_Q
    have hψdiff : ψ (α - (n : 𝓞 L)) = 0 := hdiff_P
    rw [map_sub, hψα, hψZ, sub_eq_zero] at hψdiff
    have hlin : Polynomial.aeval (AdjoinRoot.root g) (Polynomial.X - Polynomial.C (n : ZMod p)) = 0 := by
      simp [hψdiff]
    have hg_dvd : g ∣ Polynomial.X - Polynomial.C (n : ZMod p) := by
      rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hlin
    have hle1 : g.natDegree ≤ 1 := by
      have hne : Polynomial.X - Polynomial.C (n : ZMod p) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hle := Polynomial.natDegree_le_of_dvd hg_dvd hne
      rw [Polynomial.natDegree_X_sub_C] at hle
      exact hle
    have hge1 : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      exact hg.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg.ne_zero, h0]; rfl))
    omega
  have hfp_not_unit : ¬ IsUnit fp := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g₀, hg₀_irred, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfp_not_unit hfp_monic.ne_zero
  have hg₀_deg : g₀.natDegree = 1 := hfac_deg1 g₀ hg₀_irred hg₀_dvd
  obtain ⟨a₀, ha₀_root⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg₀_irred.ne_zero, hg₀_deg]; rfl)
  obtain ⟨h, hh⟩ := dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₀_root) hg₀_dvd
  have hh_ne : h ≠ 0 := fun h0 => hfp_monic.ne_zero (by rw [hh, h0, mul_zero])
  have hh_deg : h.natDegree ≥ 1 := by
    have hdeg := congrArg Polynomial.natDegree hh
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a₀) hh_ne,
      Polynomial.natDegree_X_sub_C, hfp_deg] at hdeg
    omega
  have hh_not_unit : ¬ IsUnit h := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g₁, hg₁_irred, hg₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_not_unit hh_ne
  have hg₁_deg : g₁.natDegree = 1 :=
    hfac_deg1 g₁ hg₁_irred (dvd_trans hg₁_dvd ⟨Polynomial.X - Polynomial.C a₀, by rw [hh, mul_comm]⟩)
  obtain ⟨a₁, ha₁_root⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg₁_irred.ne_zero, hg₁_deg]; rfl)
  have ha₁_h : h.IsRoot a₁ := (Polynomial.dvd_iff_isRoot).mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₁_root) hg₁_dvd)
  have ha0_fp : Polynomial.aeval a₀ fp = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.dvd_iff_isRoot).mp ⟨h, hh⟩
  have ha1_fp : Polynomial.aeval a₁ fp = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.dvd_iff_isRoot).mp
      (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₁_h)
        ⟨Polynomial.X - Polynomial.C a₀, by rw [hh, mul_comm]⟩)
  have ha01_ne : a₀ ≠ a₁ := by
    intro heq
    subst heq
    have hderiv : fp.derivative.eval a₀ = 0 := by
      have hd := congrArg Polynomial.derivative hh
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
      have hev := congrArg (Polynomial.eval a₀) hd
      simp [ha₁_h.eq_zero] at hev
      exact hev
    obtain ⟨u, v, huv⟩ := hfp_sep
    have hev := congrArg (Polynomial.eval a₀) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
    have ha0_eval : fp.eval a₀ = 0 := by simpa using ha0_fp
    rw [ha0_eval, hderiv, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  obtain ⟨φ₀, hφ₀α, hφ₀Z⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
    (ZMod p) a₀ ha0_fp
  obtain ⟨φ₁, hφ₁α, hφ₁Z⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
    (ZMod p) a₁ ha1_fp
  have hφ₀_surj : Function.Surjective φ₀ := fun z => ⟨(z.val : 𝓞 L), by
    have := hφ₀Z z.val; simp at this ⊢⟩
  have hφ₁_surj : Function.Surjective φ₁ := fun z => ⟨(z.val : 𝓞 L), by
    have := hφ₁Z z.val; simp at this ⊢⟩
  let P₀ : Ideal (𝓞 L) := RingHom.ker φ₀
  let P₁ : Ideal (𝓞 L) := RingHom.ker φ₁
  have hP₀_max : P₀.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₀ hφ₀_surj
  have hP₁_max : P₁.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₁ hφ₁_surj
  have hP₀_norm : Ideal.absNorm P₀ = p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have e := RingHom.quotientKerEquivOfSurjective hφ₀_surj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP₁_norm : Ideal.absNorm P₁ = p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have e := RingHom.quotientKerEquivOfSurjective hφ₁_surj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP01_ne : P₀ ≠ P₁ := by
    intro heq
    have hmem0 : α - (a₀.val : 𝓞 L) ∈ P₀ := by
      change φ₀ (α - (a₀.val : 𝓞 L)) = 0
      rw [map_sub, hφ₀α, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [heq] at hmem0
    have hmem1 : φ₁ (α - (a₀.val : 𝓞 L)) = 0 := hmem0
    rw [map_sub, hφ₁α, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem1
    exact ha01_ne hmem1.symm
  exact ⟨P₀, P₁, hP₀_max, hP₁_max, hP01_ne, hP₀_norm, hP₁_norm⟩

lemma minpoly_bezout_int {E : Type} [Field E] [NumberField E] (x : 𝓞 E) :
    ∃ (U V : ℤ[X]) (D : ℕ), 0 < D ∧
      U * minpoly ℤ (x : E) + V * (minpoly ℤ (x : E)).derivative = Polynomial.C (D : ℤ) := by
  classical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = minpoly ℤ (x : E) := ⟨_, rfl⟩
  obtain ⟨fQ, hfQ_eq⟩ : ∃ fQ, fQ = minpoly ℚ (x : E) := ⟨_, rfl⟩
  have hf_map_eq : f.map (algebraMap ℤ ℚ) = fQ := by
    rw [hf_eq, hfQ_eq]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.2).symm
  have hfQ_irred : Irreducible fQ := by
    rw [hfQ_eq]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (x : E))
  have hfQ_sep : fQ.Separable := PerfectField.separable_iff_squarefree.mpr hfQ_irred.squarefree
  obtain ⟨U₀, V₀, hUV₀⟩ := hfQ_sep
  let D : ℕ := (∏ k ∈ U₀.support, (U₀.coeff k).den) * (∏ k ∈ V₀.support, (V₀.coeff k).den)
  have hDpos : 0 < D :=
    Nat.mul_pos (Finset.prod_pos fun k _ => (U₀.coeff k).pos)
      (Finset.prod_pos fun k _ => (V₀.coeff k).pos)
  obtain ⟨U, hU⟩ := clear_rat_poly U₀ D (fun k hk => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hk) _)
  obtain ⟨V, hV⟩ := clear_rat_poly V₀ D (fun k hk => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hk) _)
  refine ⟨U, V, D, hDpos, ?_⟩
  rw [← hf_eq]
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU, hV,
    ← Polynomial.derivative_map, hf_map_eq, Polynomial.map_C]
  calc Polynomial.C (D : ℚ) * U₀ * fQ + Polynomial.C (D : ℚ) * V₀ * fQ.derivative
      = Polynomial.C (D : ℚ) * (U₀ * fQ + V₀ * fQ.derivative) := by ring
    _ = Polynomial.C (D : ℚ) := by rw [hUV₀, mul_one]
    _ = Polynomial.C ((algebraMap ℤ ℚ) (D : ℤ)) := by simp

lemma rat_of_cofinite_prime_subfield {E : Type} [Field E] [NumberField E] (r : E)
    (hred : ∃ (b c : 𝓞 E), c ≠ 0 ∧ (c : E) * r = (b : E) ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
        letI : v.asIdeal.IsMaximal := v.isMaximal
        letI : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
        Ideal.Quotient.mk v.asIdeal c ≠ 0 →
          Ideal.Quotient.mk v.asIdeal b / Ideal.Quotient.mk v.asIdeal c ∈
            Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal)) :
    ∃ q : ℚ, r = (q : E) := by
  classical
  by_contra hnotrat
  obtain ⟨m, hmpos, hmx_int⟩ := exists_nat_mul_isIntegral r
  let x : 𝓞 E := ⟨(m : E) * r, hmx_int⟩
  have hx_notrat : ¬ ∃ q : ℚ, (x : E) = (q : E) := by
    rintro ⟨q, hq⟩
    apply hnotrat
    refine ⟨q / m, ?_⟩
    have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
    push_cast
    rw [eq_div_iff hmE, mul_comm]
    exact hq
  obtain ⟨b, c, hc0, hcr, hred_ev⟩ := hred
  have hx_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal) := by
    filter_upwards [hred_ev, eventually_not_mem_prime hc0] with v hv hvc
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hc_ne : Ideal.Quotient.mk v.asIdeal c ≠ 0 :=
      fun h0 => hvc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    obtain ⟨n, hn⟩ := hv hc_ne
    refine ⟨(m : ℤ) * n, ?_⟩
    have hxc : x * c = (m : 𝓞 E) * b := by
      apply Subtype.ext
      push_cast
      calc ((m : E) * r) * (c : E) = (m : E) * ((c : E) * r) := by ring
        _ = (m : E) * (b : E) := by rw [hcr]
    have hqeq := congrArg (Ideal.Quotient.mk v.asIdeal) hxc
    rw [map_mul, map_mul, map_natCast] at hqeq
    have h1 : Ideal.Quotient.mk v.asIdeal x =
        (m : 𝓞 E ⧸ v.asIdeal) * (Ideal.Quotient.mk v.asIdeal b / Ideal.Quotient.mk v.asIdeal c) := by
      rw [mul_div_assoc', eq_div_iff hc_ne]
      exact hqeq
    rw [h1, ← hn]
    push_cast
    rfl
  let f : ℤ[X] := minpoly ℤ (x : E)
  have hf_monic : f.Monic := minpoly.monic hmx_int
  have hf_map_eq : f.map (algebraMap ℤ ℚ) = minpoly ℚ (x : E) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hmx_int).symm
  have hf_deg2 : 2 ≤ f.natDegree := by
    have hpos : 0 < f.natDegree := minpoly.natDegree_pos hmx_int
    by_contra hlt
    have hdeg1 : f.natDegree = 1 := by omega
    have hlin : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · have hlc1 : f.coeff 1 = 1 := by rw [← hdeg1]; exact hf_monic.leadingCoeff
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C]
        simp [hlc1]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 2)]
        simp
    have h0 : Polynomial.aeval (x : E) f = 0 := minpoly.aeval ℤ (x : E)
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    apply hx_notrat
    refine ⟨-(f.coeff 0 : ℚ), ?_⟩
    push_cast
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨U, V, D, hDpos, hUV⟩ := minpoly_bezout_int x
  have hfQ_irred : Irreducible (minpoly ℚ (x : E)) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (x : E))
  letI : Fact (Irreducible (minpoly ℚ (x : E))) := ⟨hfQ_irred⟩
  let L : Type := AdjoinRoot (minpoly ℚ (x : E))
  haveI : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hfQ_irred.ne_zero).finite
  haveI : NumberField L := ⟨⟩
  let αL : L := AdjoinRoot.root (minpoly ℚ (x : E))
  have hcomp_ZL : (algebraMap ℚ L).comp (algebraMap ℤ ℚ) = algebraMap ℤ L := RingHom.ext_int _ _
  have hαL_int : IsIntegral ℤ αL := by
    refine ⟨f, hf_monic, ?_⟩
    have h1 : Polynomial.aeval αL (f.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hf_map_eq, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (minpoly ℚ (x : E))
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_ZL] at h1
    exact h1
  let α : 𝓞 L := ⟨αL, hαL_int⟩
  have hgenL : ∀ z : L, ∃ p : ℚ[X], Polynomial.aeval αL p = z := fun z => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨p, AdjoinRoot.aeval_eq p⟩
  obtain ⟨N_ind, hN_ind_pos, hN_ind⟩ := exists_conductor_nat α hgenL
  let ι : L →ₐ[ℚ] E :=
    AdjoinRoot.liftAlgHom (minpoly ℚ (x : E)) (Algebra.ofId ℚ E) (x : E) (minpoly.aeval ℚ (x : E))
  have hι_α : ι αL = (x : E) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hf_minL : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g := by
    intro g hg
    have hQ0 : Polynomial.aeval αL (g.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_ZL]
      exact hg
    have hminL : minpoly ℚ αL = minpoly ℚ (x : E) := by
      have h1 := minpoly.algHom_eq ι ι.injective αL
      rw [hι_α] at h1
      exact h1.symm
    have hdvdQ : minpoly ℚ (x : E) ∣ g.map (algebraMap ℤ ℚ) := by
      rw [← hminL]
      exact minpoly.dvd ℚ αL hQ0
    rw [← hf_map_eq] at hdvdQ
    exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ
      hf_monic.isPrimitive).mpr hdvdQ
  have hbad_fin : {v : HeightOneSpectrum (𝓞 E) |
      Ideal.Quotient.mk v.asIdeal x ∉ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal)}.Finite :=
    Filter.eventually_cofinite.mp hx_ev
  let S_bad : Finset (HeightOneSpectrum (𝓞 E)) := hbad_fin.toFinset
  have hS_bad : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S_bad →
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal) := by
    intro v hv
    by_contra hnot
    exact hv (hbad_fin.mem_toFinset.mpr hnot)
  let M : ℕ := N_ind * D * ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal
  have hMpos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos hN_ind_pos hDpos)
      (Finset.prod_pos fun v _ => Nat.pos_of_ne_zero
        (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  exact exists_prime_not_two_ideals_of_absNorm L M hMpos fun p hp hndM =>
    two_ideals_of_split_roots α x ι hι_α f U V hf_monic hf_deg2 hf_minL N_ind D hUV hN_ind
      S_bad hS_bad p hp hndM


end PCurvatureLinearODE.Honda
#print axioms PCurvatureLinearODE.Honda.rat_of_cofinite_prime_subfield
