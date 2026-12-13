import VerifiedTalmud.Catalog

namespace Talmud.DreamContrasts
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:6:14.
MODELING: Formalize the contrasting interpretations attributed to Akiva as reported readings, not predictions. No meat excludes plenty. -/

def readings (p : Person) (shrinking : Prop) (swollen : Prop) (festival : Prop) (plenty : Prop) := p=Person.akiva ∧ (shrinking → festival ∧ ¬plenty) ∧ (swollen → festival ∧ plenty)

theorem sharedHorizon (shrinking : Prop) (swollen : Prop) (festival : Prop) (plenty : Prop) : readings Person.akiva shrinking swollen festival plenty → shrinking ∨ swollen → festival := by
  unfold readings at *
  grind

theorem diagnosticOutcome (shrinking : Prop) (swollen : Prop) (festival : Prop) (plenty : Prop) : readings Person.akiva shrinking swollen festival plenty → shrinking ∨ swollen → (plenty ↔ swollen ∧ ¬shrinking) := by
  unfold readings at *
  grind

end Talmud.DreamContrasts
