import VerifiedTalmud.Catalog

namespace Talmud.BestLiens
open Catalog
set_option autoImplicit false

def best (p : Person) (b g : Nat) := p=«rabbi-abahu» ∧ (g=b)

theorem joint (b g h : Nat) (x : best «rabbi-abahu» b g) (y : best «rabbi-abahu» b h) : g=h ∧ ¬g<h := by
  unfold best at *
  grind

theorem migration (b g h : Nat) (x : best «rabbi-abahu» b g) (y : best «rabbi-abahu» (b+h) g) : h=0 := by
  unfold best at *
  grind

end Talmud.BestLiens
