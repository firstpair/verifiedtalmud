import VerifiedTalmud.Catalog

namespace Talmud.PatriarchStandard
open Catalog
set_option autoImplicit false

def puzzle (p : Person) (c w i : Prop) := p=«rav-yosef-b-chiyya» ∧ ((c ∧ w → i))

theorem resolve (c w i : Prop) (h : puzzle «rav-yosef-b-chiyya» c w i) (a : c) (b : w) : i ∧ ¬puzzle «rav-yosef-b-chiyya» c w False := by
  unfold puzzle at *
  grind

theorem limit (c w : Prop) : (puzzle «rav-yosef-b-chiyya» c w True ∧ puzzle «rav-yosef-b-chiyya» c w False) ↔ ¬c ∨ ¬w := by
  unfold puzzle at *
  grind

end Talmud.PatriarchStandard
