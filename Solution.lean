/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

public import PCurvatureLinearODE.ChallengeAudit
public import PCurvatureLinearODE.FirstOrderAudit
public import PCurvatureLinearODE.EulerAudit
public import PCurvatureLinearODE.DihedralAudit
public import PCurvatureLinearODE.HalfAudit
public import compatibility.Tetrahedral
public import compatibility.KleinAudit
public import compatibility.GaussInterlacingAudit
public import compatibility.GaussModPAudit

/-!
# Proved Solution Module (`D02`)

Re-exports all 29 declarations matching `Challenge.lean` verbatim (all 17 archived D02
targets plus all 12 unconditional characteristic-zero algebraicity theorems proved without
`Grothendieck`, `ScalarForm`, or `GaussianModel`) with complete kernel-checked proofs
and only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

public section
