import VerifiedTalmud.Catalog

namespace Talmud.FoodOrBrine
open Catalog

/- SOURCE: Shabbat 145a:6.
MODELING: Rav distinguishes grapes from fish for brine and a food pot from the empty bowl of the illustration. -/

def permit (p : Person) (fish : Prop) (pot : Prop) := p=rav ∧ (fish ∨ pot)

theorem vesselSensitivity (fish : Prop) : ¬(permit rav fish True ↔ permit rav fish False) ↔ ¬fish := by
  unfold permit at *
  grind

theorem inferringTheSource (fish : Prop) (pot : Prop) : (permit rav fish pot → ¬pot → fish) ∧ (¬permit rav fish pot → ¬fish ∧ ¬pot) := by
  unfold permit at *
  grind

end Talmud.FoodOrBrine
