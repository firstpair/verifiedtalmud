import VerifiedTalmud.Catalog

namespace Talmud.MyrtleDream
open Catalog
set_option autoImplicit false

def reading (p : Person) (g y : Nat) := p=«rav-yosef-b-chiyya» ∧ (g=1 ∧ y=1 ∨ 2≤g ∧ 2≤y)

theorem plural (g y : Nat) (h : reading «rav-yosef-b-chiyya» g y) : (2≤g ↔ 2≤y) ∧ (g=1 ↔ y=1) := by
  unfold reading at *
  grind

theorem freedom (g : Nat) : reading «rav-yosef-b-chiyya» g 2 ∧ reading «rav-yosef-b-chiyya» g 3 ↔ 2≤g := by
  unfold reading at *
  grind

end Talmud.MyrtleDream
