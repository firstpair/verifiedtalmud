import VerifiedTalmud.Catalog

namespace Talmud.BoundaryReturn
open Catalog
set_option autoImplicit false

def ever (p : Person) (e o : Prop) := p=«rav» ∧ (e ∨ o)

theorem returning (e o : Prop) : ever «rav» e o ∧ ¬o ↔ e ∧ ¬o := by
  unfold ever at *
  grind

theorem extend (e o t : Prop) : ever «rav» (ever «rav» e o) t ↔ ever «rav» e (o ∨ t) := by
  unfold ever at *
  grind

end Talmud.BoundaryReturn
