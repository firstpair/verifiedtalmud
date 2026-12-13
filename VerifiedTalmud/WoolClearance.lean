import VerifiedTalmud.Catalog

namespace Talmud.WoolClearance
open Catalog
set_option autoImplicit false

def wool (p : Person) (e d u : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((u ↔ e ∧ ¬d))

theorem dispute (e a b : Prop) (x : wool «rabbi-shimon-b-lakish» e True a) (y : wool «rabbi-shimon-b-lakish» e False b) : (¬a ∧ b) ↔ e := by
  unfold wool at *
  grind

theorem infer (e d u : Prop) (x : wool «rabbi-shimon-b-lakish» e d u) (y : ¬u) (z : e) : d ∧ ¬wool «rabbi-shimon-b-lakish» e False u := by
  unfold wool at *
  grind

end Talmud.WoolClearance
