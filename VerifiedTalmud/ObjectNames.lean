import VerifiedTalmud.Catalog

namespace Talmud.ObjectNames
open Catalog
set_option autoImplicit false

def change (p : Person) (a n w : Prop) := p=«rav-yosef-b-chiyya» ∧ ((a → w) ∧ (n → w))

theorem excluded (a n w : Prop) (h : change «rav-yosef-b-chiyya» a n w) (q : ¬w) : ¬a ∧ ¬n := by
  unfold change at *
  grind

theorem nameOnly (a n : Prop) : (¬change «rav-yosef-b-chiyya» a n False ∧ change «rav-yosef-b-chiyya» a False False) ↔ ¬a ∧ n := by
  unfold change at *
  grind

end Talmud.ObjectNames
