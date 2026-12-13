import VerifiedTalmud.Catalog

namespace Talmud.FestivalWeddingReason
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:7:2.
MODELING: Encode the extension from the example to procreative obligation and the resulting festival restriction under Johanan’s reported rationale. -/

def exampleRule (included : Prop) (duty : Prop) := included → duty

def rationale (p : Person) (duty : Prop) (barred : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (duty → barred)

theorem application (included : Prop) (duty : Prop) (barred : Prop) : exampleRule included duty → rationale «rabbi-yochanan-b-napacha» duty barred → ¬barred → ¬included := by
  unfold exampleRule rationale at *
  grind

theorem unnecessaryConverse (included : Prop) (barred : Prop) : ¬included → barred → exampleRule included True ∧ exampleRule included False ∧ rationale «rabbi-yochanan-b-napacha» True barred ∧ rationale «rabbi-yochanan-b-napacha» False barred := by
  unfold exampleRule rationale at *
  grind

end Talmud.FestivalWeddingReason
