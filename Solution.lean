/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import PCurvatureLinearODE.ChallengeAudit
import PCurvatureLinearODE.FirstOrderAudit
import PCurvatureLinearODE.EulerAudit
import PCurvatureLinearODE.DihedralAudit
import PCurvatureLinearODE.HalfAudit
import compatibility.Tetrahedral
import compatibility.KleinAudit
import compatibility.GaussInterlacingAudit
import compatibility.GaussModPAudit
import compatibility.Family

/-!
# Solution Module & Axioms Audit (`D02`)

Re-exports all 29 declarations matching `Challenge.lean` verbatim (all 17 archived D02
targets plus all 12 unconditional characteristic-zero algebraicity theorems proved without
`Grothendieck`, `ScalarForm`, or `GaussianModel`) together with `family_of_upstream`
bridging all 17/17 targets to verbatim `PCurvatureTheory.Grothendieck` (`constantterm/gln`).
-/

-- Part I: All 17 archived D02 targets
#print axioms D02Audit.PCurvatureLinearODE.zeroCurvature_of_omegaIntegral_system
#print axioms D02Audit.PCurvatureLinearODE.hypergeom_mod_p_basis_of_interlacing
#print axioms D02Audit.PCurvatureLinearODE.fuchsian_euler_mod_p_basis
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_full_rank_system_omega
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_full_rank_scalar_omega
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_order_one_omega
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_order_one_integrality
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_order_one_algebraic_ode_omega
#print axioms D02Audit.PCurvatureLinearODE.linear_lam_litt_order_one_algebraic_ode_integrality
#print axioms D02Audit.PCurvatureLinearODE.rational_linear_ode_algebraic_of_mod_p_solutions
#print axioms D02Audit.PCurvatureLinearODE.fuchsian_euler_algebraic
#print axioms D02Audit.PCurvatureLinearODE.hypergeometric_algebraic_of_mod_p_truncations
#print axioms D02Audit.PCurvatureLinearODE.gauss_hypergeometric_interlacing_algebraic
#print axioms D02Audit.PCurvatureLinearODE.schwarz_dihedral_algebraic
#print axioms D02Audit.PCurvatureLinearODE.schwarz_tetrahedral_algebraic
#print axioms D02Audit.PCurvatureLinearODE.schwarz_octahedral_algebraic
#print axioms D02Audit.PCurvatureLinearODE.schwarz_icosahedral_algebraic

-- Part II: 12 unconditional characteristic-zero algebraicity theorems (no Grothendieck / ScalarForm / GaussianModel)
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_omega
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_integrality
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_omega
#print axioms D02Audit.Unconditional.linear_lam_litt_order_one_algebraic_ode_integrality
#print axioms D02Audit.Unconditional.fuchsian_euler_algebraic
#print axioms D02Audit.Unconditional.hypergeometric_algebraic_of_mod_p_truncations
#print axioms D02Audit.Unconditional.gauss_hypergeometric_interlacing_algebraic
#print axioms D02Audit.Unconditional.schwarz_dihedral_algebraic
#print axioms D02Audit.Unconditional.schwarz_tetrahedral_algebraic
#print axioms D02Audit.Unconditional.schwarz_tetrahedral_233
#print axioms D02Audit.Unconditional.schwarz_octahedral_algebraic
#print axioms D02Audit.Unconditional.schwarz_icosahedral_algebraic

-- Upstream 17/17 bridge to verbatim constantterm/gln PCurvatureTheory.Grothendieck
#print axioms D02Audit.PCurvatureLinearODE.family_of_upstream
