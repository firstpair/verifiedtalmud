import VerifiedTalmud.Catalog

namespace Talmud.MovableLadderWeight
open Catalog
set_option autoImplicit false

def fixed (p : Person) (m w d : Prop) := p=«rav-ashi» ∧ ((m ∧ ¬w → ¬d) ∧ (w → d))

theorem distinction (m w d : Prop) (x : fixed «rav-ashi» m w d) (y : m) : (w ↔ d) ∧ (¬d → ¬w) := by
  unfold fixed at *
  grind

theorem limit : fixed «rav-ashi» True True True ∧ fixed «rav-ashi» True False False ∧ ¬fixed «rav-ashi» True False True := by
  unfold fixed at *
  grind

end Talmud.MovableLadderWeight
