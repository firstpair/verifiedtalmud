import VerifiedTalmud.Catalog

namespace Talmud.CiderReturn
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 4:2:8.
MODELING: Yohanan’s warm and cold examples. In the cold case assume return is possible as in the text. Draw no converse from returnability alone. -/

def cases (p : Person) (warm : Prop) (fixed : Prop) (canReturn : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (warm → fixed) ∧ (¬warm → ¬fixed ∧ canReturn)

theorem unavailableReturn (warm : Prop) (fixed : Prop) (canReturn : Prop) : cases «rabbi-yochanan-b-napacha» warm fixed canReturn → ¬canReturn → warm ∧ fixed := by
  unfold cases at *
  grind

theorem converseFails  : cases «rabbi-yochanan-b-napacha» True True True ∧ cases «rabbi-yochanan-b-napacha» False False True := by
  unfold cases at *
  grind

end Talmud.CiderReturn
