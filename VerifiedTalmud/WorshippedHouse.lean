import VerifiedTalmud.Catalog

namespace Talmud.WorshippedHouse
open Catalog
set_option autoImplicit false

def house (p : Person) (b w : Prop) := p=«rav» ∧ (b ∨ w)

theorem independent (b w : Prop) : house «rav» b False ∧ house «rav» False w ↔ b ∧ w := by
  unfold house at *
  grind

theorem count (b w : Prop) (h : house «rav» b w) : (¬house «rav» False w ↔ ¬w ∧ b) ∧ house «rav» w b := by
  unfold house at *
  grind

end Talmud.WorshippedHouse
