import VerifiedTalmud.Catalog

namespace Talmud.StoredImportance
open Catalog
set_option autoImplicit false

def charge (p : Person) (a s c : Prop) := p=«rabbi-shimon-b-elazar» ∧ a ∧ s ∧ c

theorem depend (a s c : Prop) (h : c) : ¬charge «rabbi-shimon-b-elazar» a s c ↔ ¬a ∨ ¬s := by
  unfold charge at *
  grind

theorem two (a s c d : Prop) : charge «rabbi-shimon-b-elazar» a s (c ∨ d) ↔ charge «rabbi-shimon-b-elazar» a s c ∨ charge «rabbi-shimon-b-elazar» a s d := by
  unfold charge at *
  grind

end Talmud.StoredImportance
