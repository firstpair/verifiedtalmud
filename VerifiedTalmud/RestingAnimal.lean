import VerifiedTalmud.Catalog

namespace Talmud.RestingAnimal
open Catalog
set_option autoImplicit false

def blocked (p : Person) (m _s : Prop) := p=«rava» ∧ m

theorem standing (m s : Prop) (h : blocked «rava» m s) : blocked «rava» m True ∧ ¬blocked «rava» False s := by
  unfold blocked at *
  grind

theorem compare (m s n t : Prop) : (blocked «rava» m s ↔ blocked «rava» n t) ↔ (m ↔ n) := by
  unfold blocked at *
  grind

end Talmud.RestingAnimal
