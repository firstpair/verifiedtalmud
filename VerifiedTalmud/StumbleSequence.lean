import VerifiedTalmud.Catalog

namespace Talmud.StumbleSequence
open Catalog
set_option autoImplicit false

def liable (p : Person) (f b : Prop) := p=«rava» ∧ (f ∨ b)

theorem difference (b : Prop) : liable «rava» True b ∧ ¬liable «rava» False b ↔ ¬b := by
  unfold liable at *
  grind

theorem uniformity (b : Prop) : (liable «rava» True b ↔ liable «rava» False b) ↔ b := by
  unfold liable at *
  grind

end Talmud.StumbleSequence
