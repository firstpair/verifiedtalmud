import VerifiedTalmud.Catalog

namespace Talmud.VisibleWine
open Catalog
set_option autoImplicit false

def oversight (p : Person) (w d t : Prop) := p=«rav-yosef-b-chiyya» ∧ (w ∨ d ∨ t)

theorem loss (w d t : Prop) (h : oversight «rav-yosef-b-chiyya» w d t) : ¬oversight «rav-yosef-b-chiyya» w d False ↔ ¬w ∧ ¬d ∧ t := by
  unfold oversight at *
  grind

theorem uncertain (w d : Prop) : (oversight «rav-yosef-b-chiyya» w d True ↔ oversight «rav-yosef-b-chiyya» w d False) ↔ w ∨ d := by
  unfold oversight at *
  grind

end Talmud.VisibleWine
