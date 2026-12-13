import VerifiedTalmud.Catalog

namespace Talmud.CarryLiving
open Catalog
set_option autoImplicit false

def conflict (p : Person) (l a : Prop) := p=«rava» ∧ l ∧ a

theorem live (l a : Prop) : l ∧ ¬conflict «rava» l a ↔ l ∧ ¬a := by
  unfold conflict at *
  grind

theorem isolate (l a : Prop) (h : conflict «rava» l a) : l ∧ ¬conflict «rava» False a ∧ ¬conflict «rava» l False := by
  unfold conflict at *
  grind

end Talmud.CarryLiving
