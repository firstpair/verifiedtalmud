import VerifiedTalmud.Catalog

namespace Talmud.RefugeErrors
open Catalog
set_option autoImplicit false

def admission (p : Person) (b h a : Prop) := p=«rabbi-shimon-b-lakish» ∧ (b ∧ h ∧ a)

theorem single (b : Prop) : ¬admission «rabbi-shimon-b-lakish» b False False ∧ ¬ admission «rabbi-shimon-b-lakish» False b False ∧ ¬ admission «rabbi-shimon-b-lakish» False False b := by
  unfold admission at *
  grind

theorem site (h a : Prop) : (admission «rabbi-shimon-b-lakish» True h a ∧ ¬ admission «rabbi-shimon-b-lakish» False h a) ↔ h ∧ a := by
  unfold admission at *
  grind

end Talmud.RefugeErrors
