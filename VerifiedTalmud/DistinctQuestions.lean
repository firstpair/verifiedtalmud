import VerifiedTalmud.Catalog

namespace Talmud.DistinctQuestions
open Catalog

/- SOURCE: Chullin 90a:8–9.
MODELING: Pappa reconciles statements on the sinew by distinguishing eating liability from the altar issue. Use a binary question selector and a flag for offerings eaten. -/

def distinctQuestions (p : Person) (eating : Prop) (edible : Prop) := p=«rav-pappa» ∧ (eating ∨ edible)

theorem criterion (edible : Prop) : distinctQuestions «rav-pappa» True edible ∧ ¬distinctQuestions «rav-pappa» False edible ↔ ¬edible := by
  unfold distinctQuestions at *
  grind

theorem consequence (eating : Prop) : distinctQuestions «rav-pappa» eating True ∧ ¬distinctQuestions «rav-pappa» eating False ↔ ¬eating := by
  unfold distinctQuestions at *
  grind

end Talmud.DistinctQuestions
