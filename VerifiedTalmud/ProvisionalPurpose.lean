import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalPurpose
open Catalog
set_option autoImplicit false

def effects (p : Person) (k d o a : Prop) := p=«rava» ∧ ((k → o) ∧ (d → a))

theorem outcome (k d o a : Prop) (h : effects «rava» k d o a) (x : ¬o ∧ ¬a) : ¬k ∧ ¬d := by
  unfold effects at *
  grind

theorem interval : effects «rava» False False False False ∧ effects «rava» True False True False ∧ ¬effects «rava» False True False False := by
  unfold effects at *
  grind

end Talmud.ProvisionalPurpose
