import VerifiedTalmud.Catalog

namespace Talmud.PriorDirection
open Catalog
set_option autoImplicit false

def resolved (p : Person) (e w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(e ↔ w)

theorem direction (e w : Prop) (h : resolved «rabbi-yehudah-b-ilai» e w) : (e ↔ ¬w) ∧ (e ∨ w) := by
  unfold resolved at *
  grind

theorem merge (e w : Prop) (h : resolved «rabbi-yehudah-b-ilai» e w) : ¬resolved «rabbi-yehudah-b-ilai» (e ∨ w) (w ∨ e) ∧ resolved «rabbi-yehudah-b-ilai» w e := by
  unfold resolved at *
  grind

end Talmud.PriorDirection
