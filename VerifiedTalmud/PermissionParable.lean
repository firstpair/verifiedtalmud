import VerifiedTalmud.Catalog

namespace Talmud.PermissionParable
open Catalog
set_option autoImplicit false

def leave (p : Person) (i q : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∨ q)

theorem implicit (i : Prop) : (leave «rabbi-yochanan-b-napacha» i True ∧ ¬ leave «rabbi-yochanan-b-napacha» i False) ↔ ¬i := by
  unfold leave at *
  grind

theorem interpret (i q : Prop) (x : leave «rabbi-yochanan-b-napacha» i q) (y : ¬i) : q ∧ ¬ leave «rabbi-yochanan-b-napacha» i (¬q) ∧ leave «rabbi-yochanan-b-napacha» q i := by
  unfold leave at *
  grind

end Talmud.PermissionParable
