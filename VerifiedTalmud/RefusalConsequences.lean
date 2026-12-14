import VerifiedTalmud.Catalog

namespace Talmud.RefusalConsequences
open Catalog

/- SOURCE: Yevamot 108a:16–17.
MODELING: Contrast just divorce and refusal. Record resulting impediments in this case. Neither Abaye bar Avin nor Hanina bar Avin is identified with a namesake. -/

def result (divorce : Prop) (hisBar : Prop) (herBar : Prop) (priestBar : Prop) := (divorce ↔ hisBar) ∧ (divorce ↔ herBar) ∧ (divorce ↔ priestBar)

theorem noAsymmetry (divorce : Prop) (hisBar : Prop) (herBar : Prop) (priestBar : Prop) : result divorce hisBar herBar priestBar → (hisBar ↔ herBar) := by
  unfold result at *
  grind

theorem recoveringCause (divorce : Prop) (hisBar : Prop) (herBar : Prop) (priestBar : Prop) : result divorce hisBar herBar priestBar → (divorce ↔ hisBar ∨ herBar ∨ priestBar) := by
  unfold result at *
  grind

end Talmud.RefusalConsequences
