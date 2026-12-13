import VerifiedTalmud.Catalog

namespace Talmud.InspectionScopes
open Catalog

/- SOURCE: Chullin 51b:11.
MODELING: Compare coverage of the central region alone with Rav Pappa's reported whole-cavity requirement. Model completeness of coverage without a procedural prescription. -/

def restricted (central : Prop) := central

def full (p : Person) (central : Prop) (remaining : Prop) := p=«rav-pappa» ∧ central ∧ remaining

theorem missingRegion (central : Prop) (remaining : Prop) : ¬(restricted central ↔ full «rav-pappa» central remaining) ↔ central ∧ ¬remaining := by
  unfold restricted full at *
  grind

theorem failureDiagnosis (central : Prop) (remaining : Prop) : ¬full «rav-pappa» central remaining → remaining → ¬central ∧ ¬restricted central := by
  unfold restricted full at *
  grind

end Talmud.InspectionScopes
