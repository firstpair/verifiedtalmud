import VerifiedTalmud.Catalog

namespace Talmud.BlemishedValuation
open Catalog

/- SOURCE: Nazir 27b:2–5.
MODELING: The answer treats the blemished animal as money because only its value was dedicated. Leave the multiple Hamnuna entries unresolved. -/

def blemishedValuation (cash : Prop) (animal : Prop) (blemish : Prop) := cash ∨ (animal ∧ blemish)

theorem criterion (cash : Prop) (animal : Prop) (blemish : Prop) : blemishedValuation cash animal blemish ∧ ¬cash ↔ animal ∧ blemish ∧ ¬cash := by
  unfold blemishedValuation at *
  grind

theorem consequence (cash : Prop) (animal : Prop) (blemish : Prop) : blemishedValuation cash animal blemish ∧ ¬blemishedValuation cash animal False ↔ animal ∧ blemish ∧ ¬cash := by
  unfold blemishedValuation at *
  grind

/- SOURCE: Nazir 27b:6–7.
MODELING: Rava’s objection distinguishes ownership of the designated offering from similarity between the father’s and son’s obligations. Model the two severity levels without extending the conclusion to money. -/

def matchingSeverity (p : Person) (own : Prop) (parentMajor : Prop) (childMajor : Prop) := p=rava ∧ (¬own ∧ (parentMajor ↔ childMajor))

theorem matchingSeverityCase (parentMajor : Prop) (childMajor : Prop) : matchingSeverity rava False parentMajor childMajor ↔ (parentMajor ↔ childMajor) := by
  unfold matchingSeverity at *
  grind

theorem matchingSeverityResult (own : Prop) (parentMajor : Prop) (childMajor : Prop) : matchingSeverity rava own parentMajor childMajor ↔ matchingSeverity rava own childMajor parentMajor := by
  unfold matchingSeverity at *
  grind

end Talmud.BlemishedValuation
