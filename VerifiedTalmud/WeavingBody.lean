import VerifiedTalmud.Catalog

namespace Talmud.WeavingBody
open Catalog
set_option autoImplicit false

def bed (p : Person) (w m d : Prop) := p=«rabbi-yirmeyah» ∧ ((w → m ∧ ¬d) ∧ (¬w → d ∧ ¬m))

theorem exclusive (w m d : Prop) (x : bed «rabbi-yirmeyah» w m d) : (m ↔ ¬d) ∧ (m ↔ w) := by
  unfold bed at *
  grind

theorem rubbing (w m d r : Prop) (x : bed «rabbi-yirmeyah» w m d) (a : m) (b : r) : w ∧ ¬(r → ¬w) := by
  unfold bed at *
  grind

end Talmud.WeavingBody
