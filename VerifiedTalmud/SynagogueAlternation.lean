import VerifiedTalmud.Catalog

namespace Talmud.SynagogueAlternation
open Catalog
set_option autoImplicit false

def dwelling (p : Person) (h n : Prop) := p=«abaye» ∧ ((h ∨ n) ∧ ¬(h ∧ n))

theorem alternate (h n a b : Prop) (h₁ : dwelling «abaye» h n) (h₂ : dwelling «abaye» a b) : (h ↔ a) ↔ (n ↔ b) := by
  unfold dwelling at *
  grind

theorem separate (h n : Prop) (x : dwelling «abaye» h n) : dwelling «abaye» n h ∧ ¬dwelling «abaye» (h ∨ n) (n ∨ h) := by
  unfold dwelling at *
  grind

end Talmud.SynagogueAlternation
