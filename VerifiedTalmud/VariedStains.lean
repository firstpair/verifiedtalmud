import VerifiedTalmud.Catalog

namespace Talmud.VariedStains
open Catalog
set_option autoImplicit false

def possible (p : Person) (r b s : Prop) := p=«rava» ∧ (r ∧ (s → b))

theorem single (r b : Prop) (h : possible «rava» r b False) (k : ¬b) : ¬possible «rava» r b True ∧ r := by
  unfold possible at *
  grind

theorem multiple (r b : Prop) (h : possible «rava» r b True) : possible «rava» r b False ∧ ¬possible «rava» r False True := by
  unfold possible at *
  grind

end Talmud.VariedStains
