import VerifiedTalmud.Catalog

namespace Talmud.ChangedCategory
open Catalog
set_option autoImplicit false

def escape (p : Person) (m z : Prop) := p=«rava» ∧ m ∧ ¬z

theorem compare (m z : Prop) (h : m) : ¬escape «rava» m z ↔ z := by
  unfold escape at *
  grind

theorem reversal (m z : Prop) (h : escape «rava» m z) : m ∧ ¬escape «rava» m (¬z) := by
  unfold escape at *
  grind

end Talmud.ChangedCategory
