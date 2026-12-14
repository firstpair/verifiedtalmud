import VerifiedTalmud.Catalog

namespace Talmud.MaterialAnalogy
open Catalog
set_option autoImplicit false

def objection (p : Person) (h m w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((h → m) ∧ (h → ¬w))

theorem failure (h m w : Prop) (x : objection «rabbi-yehudah-b-ilai» h m w) (y : h) : ¬(m ↔ w) ∧ m := by
  unfold objection at *
  grind

theorem agreement (h m w : Prop) (x : objection «rabbi-yehudah-b-ilai» h m w) (a : m ↔ w) : ¬h ∧ ¬objection «rabbi-yehudah-b-ilai» True m w := by
  unfold objection at *
  grind

end Talmud.MaterialAnalogy
