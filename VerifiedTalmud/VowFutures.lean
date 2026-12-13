import VerifiedTalmud.Catalog

namespace Talmud.VowFutures
open Catalog
set_option autoImplicit false

def concern (p : Person) (e d : Prop) := p=«rabbi-akiva» ∧ e ∨ p=«rabbi-yohanan-b-nuri» ∧ d

theorem agree (e d : Prop) : (concern «rabbi-akiva» e d ↔ concern «rabbi-yohanan-b-nuri» e d) ↔ (e ↔ d) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold concern at *
  grind

theorem split (e d : Prop) : concern «rabbi-akiva» e d ∧ ¬concern «rabbi-yohanan-b-nuri» e d ↔ e ∧ ¬d := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold concern at *
  grind

end Talmud.VowFutures
