import VerifiedTalmud.Catalog

namespace Talmud.SandalAlternatives
open Catalog
set_option autoImplicit false

def shoe (v s c : Prop) := (v ∨ s ∨ c)

theorem hidden (s c : Prop) : (shoe True s c ∧ ¬ shoe False s c) ↔ ¬s ∧ ¬c := by
  unfold shoe at *
  grind

theorem ambiguous (s c : Prop) (h : shoe False s c) (d : ¬(s ∧ c)) : (s ↔ ¬c) ∧ shoe False c s := by
  unfold shoe at *
  grind

end Talmud.SandalAlternatives
