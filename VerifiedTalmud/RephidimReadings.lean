import VerifiedTalmud.Catalog

namespace Talmud.RephidimReadings
open Catalog

/- SOURCE: Sanhedrin 106a:14.
MODELING: Eliezer’s place-name reading and Yehoshua’s allusion. Exclusivity would be an additional interpretive assumption. -/

def nameOnly (p : Person) (place : Prop) := p=Person.eliezer ∧ place

def allusion (p : Person) (weakness : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ weakness

theorem compatibility (place : Prop) (weakness : Prop) : nameOnly Person.eliezer place → ((place → ¬weakness) ↔ ¬allusion «rabbi-yehoshua-b-hananyah» weakness) := by
  unfold nameOnly allusion at *
  grind

theorem independence  : nameOnly Person.eliezer True ∧ ¬allusion «rabbi-yehoshua-b-hananyah» False ∧ allusion «rabbi-yehoshua-b-hananyah» True ∧ ¬nameOnly Person.eliezer False := by
  unfold nameOnly allusion at *
  grind

end Talmud.RephidimReadings
