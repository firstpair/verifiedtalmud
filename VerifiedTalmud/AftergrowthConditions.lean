import VerifiedTalmud.Catalog

namespace Talmud.AftergrowthConditions
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 5:1:2.
MODELING: Hiyya’s two materials can lift but leave different duties. Track completion of the residual requirements alone, without reading the ambiguous numerical quotation as a threshold. -/

def complete (p : Person) (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) := p=«rabbi-chiyya» ∧ (untithed → allocated) ∧ (aftergrowth → eligible)

theorem differentObligations (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) : ¬allocated → eligible → (complete «rabbi-chiyya» untithed aftergrowth allocated eligible ↔ ¬untithed) := by
  unfold complete at *
  grind

theorem neitherSubstitutes (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) : untithed → aftergrowth → (complete «rabbi-chiyya» untithed aftergrowth allocated eligible ↔ allocated ∧ eligible) := by
  unfold complete at *
  grind

end Talmud.AftergrowthConditions
