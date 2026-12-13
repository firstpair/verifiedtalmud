import VerifiedTalmud.Catalog

namespace Talmud.GerarOases
open Catalog
set_option autoImplicit false

def reason (p : Person) (o r g : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (o → r ∨ g)

theorem gaza (o g : Prop) (h : reason «rabbi-yehoshua-b-levi» o False g) (x : o) : g ∧ ¬ reason «rabbi-yehoshua-b-levi» o False False := by
  unfold reason at *
  grind

theorem regional (o r : Prop) : (reason «rabbi-yehoshua-b-levi» o r True ∧ ¬ reason «rabbi-yehoshua-b-levi» o r False) ↔ o ∧ ¬r := by
  unfold reason at *
  grind

end Talmud.GerarOases
