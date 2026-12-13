import VerifiedTalmud.Catalog

namespace Talmud.UsufructAlone
open Catalog
set_option autoImplicit false

def onlyFruit (p : Person) (u f e v : Prop) := p=«rabbi-yirmeyah» ∧ (u ∧ ¬f ∧ ¬e ∧ ¬v)

theorem additionalRight (u f e v : Prop) (h : f ∨ e ∨ v) : ¬onlyFruit «rabbi-yirmeyah» u f e v := by
  unfold onlyFruit at *
  grind

theorem pastFruit (f e v : Prop) : (¬onlyFruit «rabbi-yirmeyah» True f e v ↔ f ∨ e ∨ v) ∧ onlyFruit «rabbi-yirmeyah» True False False False := by
  unfold onlyFruit at *
  grind

end Talmud.UsufructAlone
