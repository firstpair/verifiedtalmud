import VerifiedTalmud.Catalog

namespace Talmud.DualWarnings
open Catalog
set_option autoImplicit false

def warnings (p : Person) (a b w : Prop) := p=«rabbi-ila-jerusalem» ∧ ((a → w) ∧ (b → w))

theorem either (a b : Prop) : ¬warnings «rabbi-ila-jerusalem» a b False ↔ a ∨ b := by
  unfold warnings at *
  grind

theorem identity (w : Prop) : (warnings «rabbi-ila-jerusalem» True False w ∧ warnings «rabbi-ila-jerusalem» False True w) ↔ w := by
  unfold warnings at *
  grind

end Talmud.DualWarnings
