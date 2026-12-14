import VerifiedTalmud.Catalog

namespace Talmud.FreshClothDistinction
open Catalog
set_option autoImplicit false

def classification (p : Person) (c r v : Prop) := p=«rava» ∧ (c ∧ (v ↔ ¬r))

theorem contrast (c r v : Prop) (h : classification «rava» c r v) : (c ∧ ¬v ↔ r) := by
  unfold classification at *
  grind

theorem change (c r v a u : Prop) (h : classification «rava» c r v) (k : classification «rava» c a u) : (v≠u ↔ r≠a) := by
  unfold classification at *
  grind

end Talmud.FreshClothDistinction
