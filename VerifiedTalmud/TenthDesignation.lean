import VerifiedTalmud.Catalog

namespace Talmud.TenthDesignation
open Catalog
set_option autoImplicit false

def possible (p : Person) (m r s : Prop) := p=«rava» ∧ ((m → ¬r) ∧ (s → r))

theorem many (m r s : Prop) (x : possible «rava» m r s) (h : m) : ¬s ∧ ¬r := by
  unfold possible at *
  grind

theorem asymmetry (m : Prop) : (possible «rava» m True True ∧ possible «rava» m True False) ↔ ¬m := by
  unfold possible at *
  grind

end Talmud.TenthDesignation
