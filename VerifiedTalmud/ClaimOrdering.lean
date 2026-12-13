import VerifiedTalmud.Catalog

namespace Talmud.ClaimOrdering
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 5:5:2.
MODELING: Restrict to the two three-part orders given by Ila. Contrast the adjacent anonymous count-based explanation. Other reconstructions later in the passage remain open. -/

def attributed (reading : Option Person) (fineFirst : Prop) :=
  reading=none ∨ fineFirst

theorem different (f : Prop) : (attributed none f ∧ ¬attributed (some «rabbi-ila-jerusalem») f) ↔ ¬f := by
  unfold attributed
  grind

theorem lost (a : Prop) : ¬(∀ f : Prop, attributed (some «rabbi-ila-jerusalem») f ↔ a) := by
  intro h
  have x := h True
  have y := h False
  unfold attributed at *
  grind

end Talmud.ClaimOrdering
