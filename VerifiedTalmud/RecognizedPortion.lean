import VerifiedTalmud.Catalog

namespace Talmud.RecognizedPortion
open Catalog
set_option autoImplicit false

def explanation (p : Person) (v s m a : Prop) := p=«rav» ∧ ((a ↔ v ∨ s ∨ m))

theorem unseen (v s m a : Prop) (x : explanation «rav» v s m a) (k : ¬v) : (a ↔ s ∨ m) ∧ (¬a → ¬s ∧ ¬m) := by
  unfold explanation at *
  grind

theorem mark (v s a b : Prop) (h : explanation «rav» v s True a) (k : explanation «rav» v s False b) : (a≠b ↔ ¬v ∧ ¬s) := by
  unfold explanation at *
  grind

end Talmud.RecognizedPortion
