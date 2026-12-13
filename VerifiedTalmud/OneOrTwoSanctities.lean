import VerifiedTalmud.Catalog

namespace Talmud.OneOrTwoSanctities
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:7:3.
MODELING: Compare the two inferences in the closing exchange. Split means the consumed loaf works only on day one, and noNew is the ban on beginning an eruv during the festival. Neither bridge is assumed authoritative. -/

def loaf (p : Person) (split : Prop) (separate : Prop) := p=Person.eliezer ∧ (split → separate)

def reply (noNew : Prop) (separate : Prop) := noNew → ¬separate

theorem clashingEvidence (split : Prop) (noNew : Prop) (separate : Prop) : split → noNew → ¬(loaf Person.eliezer split separate ∧ reply noNew separate) := by
  unfold loaf reply at *
  grind

theorem whenNeitherDecides (split : Prop) (noNew : Prop) : (loaf Person.eliezer split True ∧ reply noNew True ∧ loaf Person.eliezer split False ∧ reply noNew False) ↔ ¬split ∧ ¬noNew := by
  unfold loaf reply at *
  grind

end Talmud.OneOrTwoSanctities
