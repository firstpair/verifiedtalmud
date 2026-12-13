import VerifiedTalmud.Catalog

namespace Talmud.RoseCrowns
open Catalog
set_option autoImplicit false

def wreath (p : Person) (g r : Prop) := p=«rabbi-yonatan» ∧ (g ∨ r)

theorem extension (g r : Prop) : wreath «rabbi-yonatan» g r ∧ ¬g ↔ r ∧ ¬g := by
  unfold wreath at *
  grind

theorem mixture (g r : Prop) (h : wreath «rabbi-yonatan» g r) : (wreath «rabbi-yonatan» g False ↔ ¬wreath «rabbi-yonatan» False r) ↔ ¬(g ∧ r) := by
  unfold wreath at *
  grind

end Talmud.RoseCrowns
