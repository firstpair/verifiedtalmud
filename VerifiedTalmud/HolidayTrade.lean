import VerifiedTalmud.Catalog

namespace Talmud.HolidayTrade
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:1:6.
MODELING: Contrast the extension reported from Johanan with a hypothetical exclusion of the festival itself. Treat the permission as retrospective only. -/

def restricted (traded : Prop) (holiday : Prop) (permitted : Prop) := traded ∧ ¬holiday → permitted

def extended (p : Person) (traded : Prop) (permitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (traded → permitted)

theorem additionalReach (traded : Prop) (holiday : Prop) (permitted : Prop) : restricted traded holiday permitted ∧ ¬extended «rabbi-yochanan-b-napacha» traded permitted ↔ traded ∧ holiday ∧ ¬permitted := by
  unfold restricted extended at *
  grind

theorem prospectiveGap (traded : Prop) : ¬traded → extended «rabbi-yochanan-b-napacha» traded True ∧ extended «rabbi-yochanan-b-napacha» traded False := by
  unfold extended at *
  grind

end Talmud.HolidayTrade
