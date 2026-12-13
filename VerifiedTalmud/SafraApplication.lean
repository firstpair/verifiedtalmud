import VerifiedTalmud.Catalog

namespace Talmud.SafraApplication
open Catalog
set_option autoImplicit false

def distinction (p : Person) (s h t : Prop) := p=«rava» ∧ ((s → h) ∧ ¬s ∧ t)

theorem rejected (s h t : Prop) (x : distinction «rava» s h t) : ¬(t → s) ∧ ¬(s ↔ t) := by
  unfold distinction at *
  grind

theorem limit : distinction «rava» False True True ∧ distinction «rava» False False True := by
  unfold distinction at *
  grind

end Talmud.SafraApplication
