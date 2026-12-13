import VerifiedTalmud.Catalog

namespace Talmud.ArkPermission
open Catalog
set_option autoImplicit false

def order (p : Person) (e a x : Prop) := p=«noah» ∧ ((e → ¬a) ∧ (x → a))

theorem transition (e a x : Prop) (h : order «noah» e a x) (q : e ∨ x) : (a ↔ x) ∧ ¬(e ∧ x) := by
  unfold order at *
  grind

theorem constant (a : Prop) : ¬(order «noah» True a False ∧ order «noah» False a True) ∧ order «noah» False a False := by
  unfold order at *
  grind

end Talmud.ArkPermission
