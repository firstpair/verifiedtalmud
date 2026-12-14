import VerifiedTalmud.Catalog

namespace Talmud.UnspecifiedFabric
open Catalog
set_option autoImplicit false

def materials (p : Person) (w l f : Prop) := p=«rabbi-shimon-b-elazar» ∧ (¬(w ∧ l) ∧ (f ↔ w ∨ l))

theorem plant (w l f : Prop) (h : materials «rabbi-shimon-b-elazar» w l f) (k : ¬w) : (f ↔ l) ∧ (¬l → ¬f) := by
  unfold materials at *
  grind

theorem disjoint (w l f : Prop) (x : materials «rabbi-shimon-b-elazar» w l f) (h : f) : (w ↔ ¬l) ∧ (l ↔ ¬w) := by
  unfold materials at *
  grind

end Talmud.UnspecifiedFabric
