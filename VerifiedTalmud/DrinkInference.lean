import VerifiedTalmud.Catalog

namespace Talmud.DrinkInference
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:2:1–4.
MODELING: Use the inference transmitted in Phineas’s name from the contrasting cases in which both food and drink are fit or neither is. Distinguish this evidence from the wider inclusion principle. -/

def agrees (p : Person) (test : Prop → Prop → Prop) := p=«rabbi-pinchas» ∧ test True True ∧ ¬test False False

theorem fit : agrees «rabbi-pinchas» And ∧ agrees «rabbi-pinchas» Or := by
  simp [agrees]

theorem openCase : ∃ a b, agrees «rabbi-pinchas» a ∧ agrees «rabbi-pinchas» b ∧ a False True ∧ ¬b False True := by
  exact ⟨Or,And,fit.2,fit.1,Or.inr trivial,fun h => h.1⟩

end Talmud.DrinkInference
