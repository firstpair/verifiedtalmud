import VerifiedTalmud.Catalog

namespace Talmud.FringePlacement
open Catalog
set_option autoImplicit false

def placement (p : Person) (t b h : Prop) := p=«rav» ∧ ((t → ¬h) ∧ (b → ¬h))

theorem restrict (t b h : Prop) (x : placement «rav» t b h) (y : h) : ¬t ∧ ¬b := by
  unfold placement at *
  grind

theorem limit (t b : Prop) : (placement «rav» t b True ∧ placement «rav» t b False) ↔ ¬t ∧ ¬b := by
  unfold placement at *
  grind

end Talmud.FringePlacement
