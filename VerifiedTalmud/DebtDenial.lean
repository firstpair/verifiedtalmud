import VerifiedTalmud.Catalog

namespace Talmud.DebtDenial
open Catalog
set_option autoImplicit false

def exempt (p : Person) (d w : Prop) := p=«rabbah-b-nachmani» ∧ (¬d ∨ w)

theorem distinct (d w : Prop) : exempt «rabbah-b-nachmani» d w ∧ d ↔ d ∧ w := by
  unfold exempt at *
  grind

theorem control (w : Prop) : exempt «rabbah-b-nachmani» False w ∧ ¬exempt «rabbah-b-nachmani» True w ↔ ¬w := by
  unfold exempt at *
  grind

end Talmud.DebtDenial
