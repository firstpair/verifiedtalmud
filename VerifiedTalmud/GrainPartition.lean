import VerifiedTalmud.Catalog

namespace Talmud.GrainPartition
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:1:4.
MODELING: Use Yudan father of Mattaniah’s answer under the external teaching that all combine. Bitten and mixed are the alternatives. Leave all other histories open. -/

def caseRule (p : Person) (split : Prop) (added : Prop) (bitten : Prop) (due : Prop) := p=«rebbi-yudan-the-father-of-rebbi-mattaniah1» ∧ (split ∧ added → (due ↔ bitten))

theorem failureDiagnosis (split : Prop) (added : Prop) (bitten : Prop) (due : Prop) : caseRule «rebbi-yudan-the-father-of-rebbi-mattaniah1» split added bitten due → ¬(due ↔ bitten) → ¬split ∨ ¬added := by
  unfold caseRule at *
  grind

theorem noMixedLiability (split : Prop) (added : Prop) (bitten : Prop) (due : Prop) : ¬bitten → due → (caseRule «rebbi-yudan-the-father-of-rebbi-mattaniah1» split added bitten due ↔ ¬split ∨ ¬added) := by
  unfold caseRule at *
  grind

end Talmud.GrainPartition
