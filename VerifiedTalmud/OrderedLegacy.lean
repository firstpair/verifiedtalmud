import VerifiedTalmud.Catalog

namespace Talmud.OrderedLegacy
open Catalog
set_option autoImplicit false

def grant (p : Person) (g m : Prop) := p=«rav-pappa» ∧ (g ∨ m)

theorem order (m : Prop) : (grant «rav-pappa» True m ∧ ¬grant «rav-pappa» False m) ↔ ¬m := by
  unfold grant at *
  grind

theorem infer (g m : Prop) (x : ¬grant «rav-pappa» g m) : ¬g ∧ ¬m ∧ grant «rav-pappa» g True ∧ grant «rav-pappa» True m := by
  unfold grant at *
  grind

end Talmud.OrderedLegacy
