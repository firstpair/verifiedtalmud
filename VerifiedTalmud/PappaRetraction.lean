import VerifiedTalmud.Catalog

namespace Talmud.PappaRetraction
open Catalog

/- SOURCE: Nazir 39a:1.
MODELING: Pappa explains the attempted challenge by contrasting transmitted doctrine with a position expected to be retracted. Treat the expectation as conditional, not evidence that the challenged text really said five. -/

def pappaRetraction (p : Person) (received : Prop) (challenged : Prop) (retract : Prop) := p=«rav-pappa» ∧ (¬received → challenged → retract)

theorem criterion (received : Prop) : pappaRetraction «rav-pappa» received True False ↔ received := by
  unfold pappaRetraction at *
  grind

theorem consequence : pappaRetraction «rav-pappa» True False False ∧ pappaRetraction «rav-pappa» False False False := by
  unfold pappaRetraction at *
  grind

end Talmud.PappaRetraction
