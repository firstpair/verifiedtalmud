import VerifiedTalmud.Catalog

namespace Talmud.PresumedStatus
open Catalog
set_option autoImplicit false

def permission (p : Person) (v d e : Prop) := p=«rav-huna» ∧ ((e ↔ v ∧ ¬d))

theorem obstruction (v d e : Prop) (h : permission «rav-huna» v d e) : ¬e ↔ (¬v ∨ d) := by
  unfold permission at *
  grind

theorem indeterminate : permission «rav-huna» False False False ∧ permission «rav-huna» True True False := by
  unfold permission at *
  grind

end Talmud.PresumedStatus
