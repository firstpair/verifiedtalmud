import VerifiedTalmud.Catalog

namespace Talmud.TextualViability
open Catalog

/- SOURCE: Chullin 42a:6–8.
MODELING: Lakish seeks a textual viability criterion. Contrast the narrower reading with an independent exclusion of a viable case. These are textual alternatives, not biological assertions. -/

def textualViability (p : Person) (viable : Prop) (independent : Prop) := p=«rabbi-shimon-b-lakish» ∧ (viable ∧ ¬independent)

theorem criterion (viable : Prop) : textualViability «rabbi-shimon-b-lakish» viable False ∧ ¬textualViability «rabbi-shimon-b-lakish» viable True ↔ viable := by
  unfold textualViability at *
  grind

theorem consequence : ¬textualViability «rabbi-shimon-b-lakish» True True ∧ ¬textualViability «rabbi-shimon-b-lakish» False True := by
  unfold textualViability at *
  grind

end Talmud.TextualViability
