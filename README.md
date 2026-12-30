# p-Curvature Linear ODE Algebraicity & Linear Lam–Litt Conjecture (Lean 4)

Machine-checked Lean 4 (`v4.34.1`) formalization of linear ODE $p$-curvature algebraicity, linear special cases of the Lam–Litt conjecture (`arXiv:2501.13175`), arbitrary-order rational-exponent Fuchsian Euler ODEs, and the Beukers–Heckman / Schwarz hypergeometric algebraicity theorems for Gauss ${}_2F_1$.

## Exact Verification Scope (Honest Distinction)

1. **14 / 17 Archived Targets Proved Completely Unconditionally Locally** (Lean `4.34.1`, `0 sorry`, `0 admit`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only — **NO `PCurvatureTheory.Grothendieck`, NO `ScalarForm`, NO `GaussianModel`**):
   - **3 core mod-$p$ / $p$-curvature bridges** (`PCurvatureLinearODE/ChallengeAudit.lean`):
     - `zeroCurvature_of_omegaIntegral_system`
     - `hypergeom_mod_p_basis_of_interlacing`
     - `fuchsian_euler_mod_p_basis`
   - **4 order-1 Linear Lam–Litt theorems** (`PCurvatureLinearODE/FirstOrderAudit.lean`, verbatim `FormalConjectures/LittProblems/1.lean` interface):
     - `D02Audit.Unconditional.linear_lam_litt_order_one_omega`
     - `D02Audit.Unconditional.linear_lam_litt_order_one_integrality`
     - `D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_omega`
     - `D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_integrality`
   - **Arbitrary-order Fuchsian Euler algebraicity** (`PCurvatureLinearODE/EulerAudit.lean`):
     - `D02Audit.Unconditional.fuchsian_euler_algebraic`
   - **All 4 Schwarz hypergeometric families** (+ genuine tetrahedral $(1/2, 1/3, 1/3)$):
     - `D02Audit.Unconditional.schwarz_dihedral_algebraic` (`PCurvatureLinearODE/DihedralAudit.lean`)
     - `D02Audit.Unconditional.schwarz_tetrahedral_algebraic` (`PCurvatureLinearODE/HalfAudit.lean`, archived parameters `(12, -1, 5, 6)`) and `schwarz_tetrahedral_233` (`compatibility/Tetrahedral.lean`, genuine $A_4$ parameters `(12, -1, 3, 6)`)
     - `D02Audit.Unconditional.schwarz_octahedral_algebraic` & `schwarz_icosahedral_algebraic` (`compatibility/KleinAudit.lean`)
   - **Both general Gauss ${}_2F_1$ hypergeometric theorems** (via `SO3Finite` + `InterlacingClassify` + `GaussInterlacing` + `GaussModPConverse` + `KleinPullback`):
     - `D02Audit.Unconditional.gauss_hypergeometric_interlacing_algebraic` (`compatibility/GaussInterlacingAudit.lean`)
     - `D02Audit.Unconditional.hypergeometric_algebraic_of_mod_p_truncations` (`compatibility/GaussModPAudit.lean`)

2. **All 17 / 17 Targets Bridged to `constantterm/gln` (`PCurvature.Main`)**:
   - The remaining **3 / 17** arbitrary-rank targets (`linear_lam_litt_full_rank_system_omega`, `linear_lam_litt_full_rank_scalar_omega`, `rational_linear_ode_algebraic_of_mod_p_solutions`) — together with all 14 above — are locally kernel-checked from verbatim `_root_.PCurvatureTheory.Grothendieck` (`PCurvature.Statement`) in `PCurvatureLinearODE/ChallengeAudit.lean` and `compatibility/Family.lean` (`family_of_upstream`).
   - `compatibility/Closed.lean` discharges `_root_.PCurvatureTheory.Grothendieck` unconditionally using `PCurvatureTheory.grothendieck` from [`constantterm/gln`](https://github.com/constantterm/gln) (`PCurvature.Main`, commit `9924a353b78b2920c20fdf585ae0e302d6206451`, MIT-verified at `~drew/gln/` 5/8 including Lean's paranoid kernel; `GaussianModel` is not rebuilt locally).

**Explicitly NOT claimed:**
- The general **nonlinear** Lam–Litt conjecture (`FormalConjectures/LittProblems/1.lean` in full generality remains open);
- The **single-solution** higher-order ($r \ge 2$) linear Lam–Litt conjecture without a full-rank Wronskian basis.

## Verification & Replay

Run `./replay.sh` with `leanprover/lean4:v4.34.1`:
- [`Challenge.lean`](Challenge.lean) — standalone pure-Mathlib target statements (all 17 archived + 12 unconditional = 29 declarations)
- [`Solution.lean`](Solution.lean) — full verified proofs + `#print axioms` audit on all 29 declarations + `family_of_upstream`
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`palomar_metadata.json`](palomar_metadata.json)

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
