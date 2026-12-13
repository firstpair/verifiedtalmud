import VerifiedTalmud.Catalog

namespace Talmud.FifthRecipients
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 2:1:13.
MODELING: Rav’s split-subject reply to the fifth objection. First and later denote application of each clause to the individual being considered. -/

def split (p : Person) (priest : Prop) (first : Prop) (later : Prop) := p=rav ∧ (first → priest) ∧ (later → ¬priest)

theorem exclusiveSubjects (priest : Prop) (first : Prop) (later : Prop) : split rav priest first later → ¬(first ∧ later) := by
  unfold split at *
  grind

theorem identifySubject (priest : Prop) (first : Prop) (later : Prop) : split rav priest first later → first ∨ later → (first ↔ priest) ∧ (later ↔ ¬priest) := by
  unfold split at *
  grind

end Talmud.FifthRecipients
