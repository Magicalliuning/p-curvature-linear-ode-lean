/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Uses the reduction to irreducible tame systems from constantterm/gln,
commit 9924a353b78b2920c20fdf585ae0e302d6206451.
-/
module

import PCurvature.ReductionToIrreducible.Main
import compatibility.Family

namespace D02Audit.PCurvatureLinearODE

/-- The remaining input here is the irreducible, tame complex case.
This reduction does not establish that case. -/
theorem family_of_irreducible (h : _root_.PCurvatureTheory.IrreducibleCase) :
    AlgebraicityFamily := family_of_upstream h.grothendieck

end D02Audit.PCurvatureLinearODE

#print axioms PCurvatureTheory.IrreducibleCase.grothendieck
#print axioms D02Audit.PCurvatureLinearODE.family_of_irreducible
