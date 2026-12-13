import VerifiedTalmud.Catalog

namespace Talmud.SeasonalPractice
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:5.
MODELING: The report about Yohanan ben Zakkai concerns both seasons. Contrast it with occasional use without inferring exclusive periods for Yannai. -/

def pattern (p : Person) (summer : Prop) (winter : Prop) := p=«rabban-yochanan-b-zakkai» ∧ summer ∧ winter

theorem counterseason (summer : Prop) (winter : Prop) : (summer ∨ winter) ∧ ¬pattern «rabban-yochanan-b-zakkai» summer winter ↔ (summer ↔ ¬winter) := by
  unfold pattern at *
  grind

theorem seasonSelection (summer : Prop) (winter : Prop) : pattern «rabban-yochanan-b-zakkai» summer winter ↔ ∀ t : Prop, (t → summer) ∧ (¬t → winter) := by
  unfold pattern
  constructor
  · grind
  · intro h; have a := h True; have b := h False; grind

end Talmud.SeasonalPractice
