import VerifiedTalmud.Catalog

namespace Talmud.ProtectorExamples
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:16–17.
MODELING: Compare the two variants of the homily through their common contrast, using Daniel's rescue as the second example. An effective intervention is one securing rescue. Do not universalize this narrative. -/

def exampleCase (p : Person) (humanRescue : Prop) (divineRescue : Prop) (effective : Prop) := p=«daniel» ∧ divineRescue ∧ (effective ↔ humanRescue ∨ divineRescue)

def limit (promises : Prop) (humanRescue : Prop) := promises ∧ ¬humanRescue

theorem beyondPromises (promises : Prop) (humanRescue : Prop) (divineRescue : Prop) (effective : Prop) : exampleCase «daniel» humanRescue divineRescue effective → limit promises humanRescue → effective ∧ ¬(effective ↔ humanRescue) := by
  unfold exampleCase limit at *
  grind

theorem blockedInference (promises : Prop) (humanRescue : Prop) (divineRescue : Prop) (effective : Prop) : exampleCase «daniel» humanRescue divineRescue effective → (effective ∧ ¬(promises → humanRescue) ↔ limit promises humanRescue) := by
  unfold exampleCase limit at *
  grind

end Talmud.ProtectorExamples
