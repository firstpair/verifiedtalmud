import VerifiedTalmud.Catalog

namespace Talmud.QuarantineSight
open Catalog

/- SOURCE: Chullin 10b:14.
MODELING: Use the case of a priest already home, assuming he cannot see the mark there. Model only the textual argument about ritual validity. -/

def reported (absent : Prop) (valid : Prop) := absent → valid

def visibility (absent : Prop) (sees : Prop) := absent → ¬sees

def necessity (sees : Prop) (valid : Prop) := valid → sees

theorem counterexample (absent : Prop) (sees : Prop) (valid : Prop) : reported absent valid → visibility absent sees → absent → ¬necessity sees valid := by
  unfold reported visibility necessity at *
  grind

theorem repairNeeded (absent : Prop) (sees : Prop) (valid : Prop) : reported absent valid → necessity sees valid → ¬sees → ¬absent := by
  unfold reported necessity at *
  grind

end Talmud.QuarantineSight
