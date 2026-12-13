import VerifiedTalmud.Catalog

namespace Talmud.FixedPetition
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:4:1.
MODELING: Eliezer’s criticism of fixed prayer and Yehoshua’s brief formula in danger. No assumption that brevity entails fixation. -/

def quality (p : Person) (fixed : Prop) (supplication : Prop) := p=Person.eliezer ∧ (fixed → ¬supplication)

def response (p : Person) (danger : Prop) (shortForm : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (danger → shortForm)

theorem requiredDistinction (fixed : Prop) (supplication : Prop) (danger : Prop) (shortForm : Prop) : quality Person.eliezer fixed supplication → response «rabbi-yehoshua-b-hananyah» danger shortForm → danger → supplication → shortForm ∧ ¬fixed := by
  unfold quality response at *
  grind

theorem noInherentCollision  : quality Person.eliezer False True ∧ response «rabbi-yehoshua-b-hananyah» True True := by
  unfold quality response at *
  grind

end Talmud.FixedPetition
