import VerifiedTalmud.Catalog

namespace Talmud.GleaningWine
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:3:1–2.
MODELING: The baraita prints Yudan and the translation has Judah. Use the printed name only, without identifying a particular Yudan across passages. Test support by local practice for wine and, by the proposed extension, oil. No denial of other proofs. -/

def both (p : Person) (pressGrapes : Prop) (pressOlives : Prop) := p=«rabbi-yudan» ∧ (pressGrapes ∧ pressOlives)

theorem criterion (pressGrapes : Prop) (pressOlives : Prop) : pressGrapes ∧ ¬both «rabbi-yudan» pressGrapes pressOlives ↔ pressGrapes ∧ ¬pressOlives := by
  unfold both at *
  grind

theorem consequence (pressGrapes : Prop) (pressOlives : Prop) : both «rabbi-yudan» True pressOlives ∧ ¬both «rabbi-yudan» pressGrapes pressOlives ↔ ¬pressGrapes ∧ pressOlives := by
  unfold both at *
  grind

end Talmud.GleaningWine
