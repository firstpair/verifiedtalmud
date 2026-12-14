import VerifiedTalmud.Catalog

namespace Talmud.KoyClassification
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 2:6:6.
MODELING: Limit to the two explanations of the priestly gifts obligation. Leave the identity of the tanna called Elazar unresolved. -/

def exempt (uncertain : Prop) (owed : Prop) := uncertain → ¬owed

def liable (species : Prop) (owed : Prop) := species → owed

theorem competingDescriptions (uncertain : Prop) (species : Prop) (owed : Prop) : exempt uncertain owed → liable species owed → ¬(uncertain ∧ species) := by
  unfold exempt liable at *
  grind

theorem whenObligationDecides (uncertain : Prop) (species : Prop) (owed : Prop) : exempt uncertain owed → liable species owed → uncertain ∨ species → ((owed ↔ species) ∧ (¬owed ↔ uncertain)) := by
  unfold exempt liable at *
  grind

end Talmud.KoyClassification
