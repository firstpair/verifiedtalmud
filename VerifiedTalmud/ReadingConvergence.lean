import VerifiedTalmud.Catalog

namespace Talmud.ReadingConvergence
open Catalog

/- SOURCE: Pesachim 50a:19.
MODELING: For Nahman bar Isaac’s contrast track whether each practice changes between periods. The present mismatch can become agreement through changing exactly one of two binary conventions. -/

def transition (p : Person) (sameWriting : Prop) (readingChanges : Prop) (matched : Prop) := p=«rav-nahman-b-yitzhak» ∧ (matched ↔ (sameWriting ↔ readingChanges))

theorem unchangedWriting (readingChanges : Prop) (matched : Prop) : transition «rav-nahman-b-yitzhak» True readingChanges matched → (matched ↔ readingChanges) := by
  unfold transition at *
  grind

theorem bothChangesFail (matched : Prop) : transition «rav-nahman-b-yitzhak» False True matched → ¬matched := by
  unfold transition at *
  grind

end Talmud.ReadingConvergence
