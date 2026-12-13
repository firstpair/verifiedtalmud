import VerifiedTalmud.Catalog

namespace Talmud.SacredTransition
open Catalog

/- SOURCE: Chullin 26b:11–12.
MODELING: Use the two adjacent holy days alone. Dosa's descending formula is compared with the actual order without determining the preferred wording. -/

def orderRule (festivalFirst : Prop) (signal : Prop) (separation : Prop) := (signal ↔ festivalFirst) ∧ (separation ↔ ¬festivalFirst)

def descent (p : Person) (festivalFirst : Prop) := p=«rabbi-dosa» ∧ ¬festivalFirst

theorem exclusiveObservances (festivalFirst : Prop) (signal : Prop) (separation : Prop) : orderRule festivalFirst signal separation → (signal ↔ ¬separation) := by
  unfold orderRule at *
  grind

theorem readingTheDirection (festivalFirst : Prop) (signal : Prop) (separation : Prop) : orderRule festivalFirst signal separation → (descent «rabbi-dosa» festivalFirst ↔ separation ∧ ¬signal) := by
  unfold orderRule descent at *
  grind

end Talmud.SacredTransition
