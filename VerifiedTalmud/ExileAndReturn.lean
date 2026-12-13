import VerifiedTalmud.Catalog

namespace Talmud.ExileAndReturn
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:3:4.
MODELING: Use Josiah's stated warning that taking the ark into exile would preclude restoration. Assume hiding blocks travel in the narrative, without guaranteeing restoration. -/

def warning (p : Person) (travels : Prop) (restored : Prop) := p=«josiah» ∧ (travels → ¬restored)

def measure (travels : Prop) (hidden : Prop) := hidden → ¬travels

theorem whyTheMeasureAddressesThisRisk (travels : Prop) (hidden : Prop) : measure travels hidden → hidden → warning «josiah» travels True ∧ warning «josiah» travels False := by
  unfold warning measure at *
  grind

theorem noNecessaryConcealment (travels : Prop) (restored : Prop) : warning «josiah» travels restored → restored → ¬travels ∧ measure False travels ∧ measure True travels := by
  unfold warning measure at *
  grind

end Talmud.ExileAndReturn
