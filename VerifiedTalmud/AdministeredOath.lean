import VerifiedTalmud.Catalog

namespace Talmud.AdministeredOath
open Catalog
set_option autoImplicit false

def liable (p : Person) (s d : Prop) := p=«rabbi-meir» ∧ (s ∨ d)

theorem court (s d : Prop) : ¬(liable «rabbi-meir» s d ↔ liable «rabbi-meir» s (¬d)) ↔ ¬s := by
  unfold liable at *
  grind

theorem difference (s d : Prop) : ¬liable «rabbi-meir» s d ↔ ¬s ∧ ¬d := by
  unfold liable at *
  grind

end Talmud.AdministeredOath
