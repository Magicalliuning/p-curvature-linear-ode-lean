/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

import PCurvature.Main
import compatibility.Family

namespace D02Audit.PCurvatureLinearODE

theorem algebraicityFamily : AlgebraicityFamily :=
  family_of_upstream _root_.PCurvatureTheory.grothendieck

end D02Audit.PCurvatureLinearODE

#print axioms PCurvatureTheory.grothendieck
#print axioms D02Audit.PCurvatureLinearODE.algebraicityFamily
