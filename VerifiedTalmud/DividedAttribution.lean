import VerifiedTalmud.Catalog

namespace Talmud.DividedAttribution
open Catalog

/- SOURCE: Zevachim 44a:17.
MODELING: Test the Gemara's objection under a binary assignment to Meir or the Rabbis. Use the two proposed identifying markers, with no inference about the subsequent answer. -/

def clues (p : Person) (firstMeir : Prop) (lastMeir : Prop) (oil : Prop) (omission : Prop) := p=«rabbi-meir» ∧ (oil → firstMeir) ∧ (omission → ¬lastMeir)

def uniform (firstMeir : Prop) (lastMeir : Prop) := firstMeir ↔ lastMeir

theorem attributionSplit (firstMeir : Prop) (lastMeir : Prop) (oil : Prop) (omission : Prop) : clues «rabbi-meir» firstMeir lastMeir oil omission → oil → omission → ¬uniform firstMeir lastMeir := by
  unfold clues uniform at *
  grind

theorem costOfUnification (firstMeir : Prop) (lastMeir : Prop) (oil : Prop) (omission : Prop) : clues «rabbi-meir» firstMeir lastMeir oil omission → uniform firstMeir lastMeir → (firstMeir → ¬omission) ∧ (¬firstMeir → ¬oil) := by
  unfold clues uniform at *
  grind

end Talmud.DividedAttribution
