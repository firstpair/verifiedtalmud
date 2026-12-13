import VerifiedTalmud.Catalog

namespace Talmud.PublicSecondPassover
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:1:3.
MODELING: In the Temple construction case compare the individual restriction with Judah’s extension from Hezekiah. Available includes the other prerequisites. -/

def limited (available : Prop) (publicCase : Prop) (celebrate : Prop) := celebrate ↔ available ∧ ¬publicCase

def extended (p : Person) (available : Prop) (celebrate : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (celebrate ↔ available)

theorem disagreement (available : Prop) (publicCase : Prop) (celebrate : Prop) : ¬(limited available publicCase celebrate ↔ extended «rabbi-yehudah-b-ilai» available celebrate) ↔ available ∧ publicCase := by
  unfold limited extended at *
  grind

theorem sharedAffirmative (available : Prop) (publicCase : Prop) (celebrate : Prop) : limited available publicCase celebrate ∧ extended «rabbi-yehudah-b-ilai» available celebrate ∧ celebrate ↔ celebrate ∧ available ∧ ¬publicCase := by
  unfold limited extended at *
  grind

end Talmud.PublicSecondPassover
