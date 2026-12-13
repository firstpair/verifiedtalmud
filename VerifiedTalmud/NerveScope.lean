import VerifiedTalmud.Catalog

namespace Talmud.NerveScope
open Catalog
set_option autoImplicit false

def nerve (p : Person) (m t : Prop) := p=«rav» ∧ ¬m ∧ t ∨ p=«ulla» ∧ m ∧ ¬t

theorem scope (m t : Prop) (h : nerve «rav» m t ∨ nerve «ulla» m t) : (m ↔ ¬t) ∧ (t ↔ nerve «rav» m t) := by
  have distinct : «rav» ≠ «ulla» := by decide
  unfold nerve at *
  grind

theorem limits (m t : Prop) : (¬nerve «rav» m t ∧ ¬nerve «ulla» m t) ↔ (m ↔ t) := by
  have distinct : «rav» ≠ «ulla» := by decide
  unfold nerve at *
  grind

end Talmud.NerveScope
