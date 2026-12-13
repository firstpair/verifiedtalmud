import VerifiedTalmud.Catalog

namespace Talmud.RendingOverlap
open Catalog
set_option autoImplicit false

def responses (p : Person) (c t r : Prop) := p=«rabbi-elazar-b-pedat» ∧ (r ∧ (t ↔ c))

theorem objection (c t r : Prop) (h : responses «rabbi-elazar-b-pedat» c t r) : (r ∧ t ↔ c) ∧ (¬c → r ∧ ¬t) := by
  unfold responses at *
  grind

theorem agreement (c t r u : Prop) (h : responses «rabbi-elazar-b-pedat» c t r) (k : responses «rabbi-elazar-b-pedat» (¬c) u r) : r ∧ (t ↔ ¬u) := by
  unfold responses at *
  grind

end Talmud.RendingOverlap
