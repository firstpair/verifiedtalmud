import VerifiedTalmud.Catalog

namespace Talmud.LaceAndSpitting
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:3:7.
MODELING: Test Rav’s essence claim as a condition of removal against the two required acts. Measure only satisfaction of these requirements. -/

def core (p : Person) (untied : Prop) (removed : Prop) := p=rav ∧ (removed → untied)

def requirements (removed : Prop) (spat : Prop) := removed ∧ spat

theorem necessaryElement (untied : Prop) (removed : Prop) (spat : Prop) : core rav untied removed → requirements removed spat → untied := by
  unfold core requirements at *
  grind

theorem failedSufficiency (untied : Prop) (removed : Prop) (spat : Prop) : untied → (core rav untied removed ∧ ¬requirements removed spat ↔ ¬removed ∨ ¬spat) := by
  unfold core requirements at *
  grind

end Talmud.LaceAndSpitting
