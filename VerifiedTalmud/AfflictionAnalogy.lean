import VerifiedTalmud.Catalog

namespace Talmud.AfflictionAnalogy
open Catalog

/- SOURCE: Yoma 74b:14–15.
MODELING: Retain both anonymous assignments of the manna explanations to Ammi and Assi. Compare lack of a reserve with the visual explanation invoked by Yosef and applied by Abaye. These represent textual arguments only. -/

def visual (p : Person) (day visible : Prop) :=
 (p=«rav-yosef-b-chiyya» ∧ visible) ∨ (p=abaye ∧ day)

theorem proxy (d v : Prop) : (visual «rav-yosef-b-chiyya» d v ↔ visual abaye d v) ↔ (d ↔ v) := by
  have ne : «rav-yosef-b-chiyya»≠abaye := by decide
  unfold visual; grind

theorem strict (d v : Prop) (h : d → v) : ¬(visual «rav-yosef-b-chiyya» d v ↔ visual abaye d v) ↔ v ∧ ¬d := by
  have ne : «rav-yosef-b-chiyya»≠abaye := by decide
  unfold visual; grind

end Talmud.AfflictionAnalogy
