/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
Checks both routes against the original scalar theorem declaration
of constantterm/gln 9924a353b78b.
-/
module

import PCurvature.EquivalentForms.Variants
import compatibility.Family

namespace D02Audit
open _root_.PCurvatureLinearODE.Transfer

theorem exact_scalar :
    _root_.PCurvatureLinearODE.ScalarCriterion ↔ _root_.PCurvatureTheory.ScalarForm :=
  Iff.rfl

theorem via_local_transfer (h : _root_.PCurvatureTheory.Grothendieck) :
    _root_.PCurvatureTheory.ScalarForm := exact_scalar.mp (scalar_of_upstream h)

theorem via_original_transfer (h : _root_.PCurvatureTheory.Grothendieck) :
    _root_.PCurvatureLinearODE.ScalarCriterion := exact_scalar.mpr h.scalarForm

end D02Audit

#print axioms PCurvatureTheory.Grothendieck.scalarForm
#print axioms D02Audit.exact_scalar
#print axioms D02Audit.via_local_transfer
#print axioms D02Audit.via_original_transfer
