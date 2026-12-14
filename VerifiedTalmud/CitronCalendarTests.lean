import VerifiedTalmud.Catalog

namespace Talmud.CitronCalendarTests
open Catalog
set_option autoImplicit false

def gates (p : Person) (g h t b : Prop) := p=«shimon-bar-yochai» ∧ ((t → g ∧ h) ∧ (b → ¬g ∧ ¬h))

theorem crossing (g h t b : Prop) (x : gates «shimon-bar-yochai» g h t b) (k : ¬(g ↔ h)) : ¬t ∧ ¬b := by
  unfold gates at *
  grind

theorem exclusive (g h t b : Prop) (x : gates «shimon-bar-yochai» g h t b) (h1 : t ∨ b) : (g ↔ h) ∧ (t ↔ g) ∧ ¬(t ∧ b) := by
  unfold gates at *
  grind

end Talmud.CitronCalendarTests
