import VerifiedTalmud.Catalog

namespace Talmud.DryAtOutset
open Catalog
set_option autoImplicit false

def scope (p : Person) (w q a : Prop) := p=«rabbi-yitzhak» ∧ ((q ↔ w) ∧ a)

theorem contrast (w q a : Prop) (h : scope «rabbi-yitzhak» w q a) : (q≠a ↔ ¬w) := by
  unfold scope at *
  grind

theorem need (w q a : Prop) (h : scope «rabbi-yitzhak» w q a) (k : ¬q) : ¬w ∧ a := by
  unfold scope at *
  grind

end Talmud.DryAtOutset
