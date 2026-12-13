import VerifiedTalmud.Catalog

namespace Talmud.HangingBoundary
open Catalog
set_option autoImplicit false

def permission (who : Person) (w s p : Prop) := who=«rav» ∧ ((s ∧ p → w))

theorem ruin (w s p : Prop) (x : permission «rav» w s p) (y : ¬w) (z : p) : ¬s := by
  unfold permission at *
  grind

theorem openCase (w s : Prop) : (permission «rav» w s True ∧ permission «rav» w s False) ↔ w ∨ ¬s := by
  unfold permission at *
  grind

end Talmud.HangingBoundary
