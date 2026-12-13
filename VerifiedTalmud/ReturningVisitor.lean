import VerifiedTalmud.Catalog

namespace Talmud.ReturningVisitor
open Catalog
set_option autoImplicit false

def reply (p : Person) (g c r : Prop) := p=«rebbi-abba-b-abba-b-mamal» ∧ (g ∧ (r → c))

theorem scruple (g c r : Prop) (x : reply «rebbi-abba-b-abba-b-mamal» g c r) (y : ¬c) : g ∧ ¬r := by
  unfold reply at *
  grind

theorem nonproof : reply «rebbi-abba-b-abba-b-mamal» True True True ∧ reply «rebbi-abba-b-abba-b-mamal» True False False := by
  unfold reply at *
  grind

end Talmud.ReturningVisitor
