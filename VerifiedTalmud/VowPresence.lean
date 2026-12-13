import VerifiedTalmud.Catalog

namespace Talmud.VowPresence
open Catalog
set_option autoImplicit false

def objection (p : Person) (v w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v ∧ ¬w)

theorem asymmetry (v w : Prop) : (objection «rabbi-yochanan-b-napacha» v w ∨ objection «rabbi-yochanan-b-napacha» w v) ↔ (v ↔ ¬w) := by
  unfold objection at *
  grind

theorem transitive (v w x : Prop) (h : ¬ objection «rabbi-yochanan-b-napacha» v w) (k : ¬ objection «rabbi-yochanan-b-napacha» w x) : ¬ objection «rabbi-yochanan-b-napacha» v x := by
  unfold objection at *
  grind

end Talmud.VowPresence
