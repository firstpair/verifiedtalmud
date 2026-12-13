import VerifiedTalmud.Catalog

namespace Talmud.OathForm
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:1:8.
MODELING: Compare the two cases in the resolution for Yehuda. Biblical denotes resemblance to a Torah oath. PriorKnowledge is whether the knowledge requirement is met, with other grounds held fixed. -/

def resolution (p : Person) (knows : Prop) (biblical : Prop) (priorKnowledge : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (priorKnowledge ↔ ¬biblical ∨ knows)

theorem explanatoryContrast (priorKnowledge : Prop) : (resolution «rabbi-yehudah-b-ilai» True True priorKnowledge ↔ resolution «rabbi-yehudah-b-ilai» True False priorKnowledge) ∧ ¬(resolution «rabbi-yehudah-b-ilai» False True priorKnowledge ↔ resolution «rabbi-yehudah-b-ilai» False False priorKnowledge) := by
  unfold resolution at *
  grind

theorem reverseClassification (knows : Prop) (biblical : Prop) (priorKnowledge : Prop) : resolution «rabbi-yehudah-b-ilai» knows biblical priorKnowledge → (¬priorKnowledge ↔ biblical ∧ ¬knows) := by
  unfold resolution at *
  grind

end Talmud.OathForm
