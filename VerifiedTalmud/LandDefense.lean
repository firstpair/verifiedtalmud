import VerifiedTalmud.Catalog

namespace Talmud.LandDefense
open Catalog
set_option autoImplicit false

def reading (p : Person) (s l k : Prop) := p=«rav-yosef-b-chiyya» ∧ s ∧ (l ∨ k)

theorem difference (s l k : Prop) : reading «rav-yosef-b-chiyya» s l k ∧ ¬reading «rav-yosef-b-chiyya» s False k ↔ s ∧ l ∧ ¬k := by
  unfold reading at *
  grind

theorem analogy (l k : Prop) (h : l ∨ k) : reading «rav-yosef-b-chiyya» True l k ∧ ¬reading «rav-yosef-b-chiyya» False l k := by
  unfold reading at *
  grind

end Talmud.LandDefense
