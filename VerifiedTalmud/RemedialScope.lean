import VerifiedTalmud.Catalog

namespace Talmud.RemedialScope
open Catalog

/- SOURCE: Menachot 6b:8–16.
MODELING: Compare the narrow left-hand interpretation of Ben Beteira with Rav’s broader repair rule as discussed here. No identification of the ambiguous Ben Beteira. -/

def remedialScope (p : Person) (left : Prop) (other : Prop) (restored : Prop) := p=rav ∧ (restored ∧ (left ∨ other))

theorem criterion (left : Prop) (other : Prop) (restored : Prop) : remedialScope rav left other restored ∧ ¬(restored ∧ left) ↔ restored ∧ other ∧ ¬left := by
  unfold remedialScope at *
  grind

theorem consequence (left : Prop) (other : Prop) : remedialScope rav left other True ∧ ¬remedialScope rav left other False ↔ left ∨ other := by
  unfold remedialScope at *
  grind

end Talmud.RemedialScope
