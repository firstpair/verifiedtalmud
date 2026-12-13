import VerifiedTalmud.Catalog

namespace Talmud.FragmentAnswer
open Catalog
set_option autoImplicit false

def objection (s t b : Prop) := ((s ∧ t → ¬b))

theorem force (s t : Prop) (x : objection s t True) (h : s) : ¬t := by
  unfold objection at *
  grind

theorem unresolved (s t : Prop) : (objection s t True ∧ objection s (¬t) True) ↔ ¬s := by
  unfold objection at *
  grind

end Talmud.FragmentAnswer
