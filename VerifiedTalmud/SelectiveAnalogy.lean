import VerifiedTalmud.Catalog

namespace Talmud.SelectiveAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (l t : Prop) := p=«rava» ∧ (l ∧ ¬t)

theorem scope (l t : Prop) (x : analogy «rava» l t) : ¬(l → t) ∧ ¬(l ↔ t) := by
  unfold analogy at *
  grind

theorem limit (l t : Prop) (x : analogy «rava» l t) (g : Prop) (h : g → (l → t)) : ¬g ∧ ¬(g ↔ l) := by
  unfold analogy at *
  grind

end Talmud.SelectiveAnalogy
