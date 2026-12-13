import VerifiedTalmud.Catalog

namespace Talmud.AgencyWindow
open Catalog
set_option autoImplicit false

def possible (p : Person) (e a : Prop) := p=«rava» ∧ e ∧ a

theorem boundary (e a : Prop) : a ∧ ¬possible «rava» e a ↔ a ∧ ¬e := by
  unfold possible at *
  grind

theorem later (e a : Prop) : possible «rava» e a ∧ ¬possible «rava» e False ↔ e ∧ a := by
  unfold possible at *
  grind

end Talmud.AgencyWindow
