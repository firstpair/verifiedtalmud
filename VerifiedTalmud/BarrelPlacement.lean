import VerifiedTalmud.Catalog

namespace Talmud.BarrelPlacement
open Catalog
set_option autoImplicit false

def placement (p : Person) (u r : Prop) := p=«rav-sheshet» ∧ u ∧ ¬r ∨ p=«rabbi-yochanan-b-napacha» ∧ r

theorem barrel (u r : Prop) (h : placement «rav-sheshet» u r) : u ∧ ¬placement «rabbi-yochanan-b-napacha» u r := by
  have distinct : «rav-sheshet» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold placement at *
  grind

theorem boundary (u r : Prop) : (¬placement «rav-sheshet» u r ∧ ¬placement «rabbi-yochanan-b-napacha» u r) ↔ ¬u ∧ ¬r := by
  have distinct : «rav-sheshet» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold placement at *
  grind

end Talmud.BarrelPlacement
