import VerifiedTalmud.Catalog

namespace Talmud.PersonalOverride
open Catalog

/- SOURCE: Pesachim 72b:2–3.
MODELING: Ashi tests a general override against the reply limiting it to this agent. Treat these as two candidate grounds rather than a final decision. -/

def general (p : Person) (other : Prop) (own : Prop) := p=«rav-ashi» ∧ (own ∨ other)

theorem differenceInScope (other : Prop) (own : Prop) : ¬(general «rav-ashi» other own ↔ own) ↔ other ∧ ¬own := by
  unfold general at *
  grind

theorem recoveringTheIndividualCase (other : Prop) (own : Prop) : general «rav-ashi» other own → (general «rav-ashi» False own ↔ own) := by
  unfold general at *
  grind

end Talmud.PersonalOverride
