import VerifiedTalmud.Catalog

namespace Talmud.OathBreadthReading
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:4:8.
MODELING: Compare the two examples in Johanan’s report. General contrasts with a vow naming only the commanded occasion. Model performance rather than penalties. -/

def cases (p : Person) (generalMatza : Prop) (generalShade : Prop) (eat : Prop) (sit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (eat ↔ ¬generalMatza) ∧ (sit ↔ ¬generalShade)

theorem parallelResults (generalMatza : Prop) (generalShade : Prop) (eat : Prop) (sit : Prop) : cases «rabbi-yochanan-b-napacha» generalMatza generalShade eat sit → ((eat ↔ sit) ↔ (generalMatza ↔ generalShade)) := by
  unfold cases at *
  grind

theorem mixedScope (generalMatza : Prop) (generalShade : Prop) (eat : Prop) (sit : Prop) : cases «rabbi-yochanan-b-napacha» generalMatza generalShade eat sit → (eat ∧ ¬sit ↔ ¬generalMatza ∧ generalShade) := by
  unfold cases at *
  grind

end Talmud.OathBreadthReading
