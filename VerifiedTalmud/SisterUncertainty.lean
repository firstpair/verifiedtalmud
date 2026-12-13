import VerifiedTalmud.Catalog

namespace Talmud.SisterUncertainty
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:7:1–2.
MODELING: The commentary distinguishes certain and uncertain objects of release. For a single brother facing two possible sisters, test coverage under either identification. -/

def sisterUncertainty (first : Prop) (second : Prop) (actualFirst : Prop) := (actualFirst → first) ∧ (¬actualFirst → second)

theorem criterion (first : Prop) (second : Prop) : sisterUncertainty first second True ∧ sisterUncertainty first second False ↔ first ∧ second := by
  unfold sisterUncertainty at *
  grind

theorem consequence (actualFirst : Prop) : sisterUncertainty True False actualFirst ↔ actualFirst := by
  unfold sisterUncertainty at *
  grind

end Talmud.SisterUncertainty
