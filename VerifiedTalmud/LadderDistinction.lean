import VerifiedTalmud.Catalog

namespace Talmud.LadderDistinction
open Catalog
set_option autoImplicit false

def possibilities (p : Person) (k l a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((¬k → l) ∧ (a → l))

theorem negative (k l a : Prop) (x : possibilities «rabbi-yehudah-b-ilai» k l a) (y : ¬l) : k ∧ ¬a := by
  unfold possibilities at *
  grind

theorem openCase : possibilities «rabbi-yehudah-b-ilai» True False False ∧ possibilities «rabbi-yehudah-b-ilai» True True False := by
  unfold possibilities at *
  grind

end Talmud.LadderDistinction
