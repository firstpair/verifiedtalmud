import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalExceptions
open Catalog

/- SOURCE: Pesachim 77a:9–10.
MODELING: Compare the two hypothetical limitations on the cited communal rule. Atonement and enabling are distinct grounds. -/

def first (atones : Prop) (included : Prop) := included ↔ atones

def second (enables : Prop) (included : Prop) := included ↔ enables

theorem insufficientSingleText (atones : Prop) (enables : Prop) (included : Prop) : ¬(atones ↔ enables) → ¬(first atones included ∧ second enables included) := by
  unfold first second at *
  grind

theorem commonCase (atones : Prop) (enables : Prop) (included : Prop) : atones → enables → (first atones included ↔ second enables included) ∧ (first atones included ↔ included) := by
  unfold first second at *
  grind

end Talmud.ReciprocalExceptions
