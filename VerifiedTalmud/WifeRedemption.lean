import VerifiedTalmud.Catalog

namespace Talmud.WifeRedemption
open Catalog
set_option autoImplicit false

def hands (p : Person) (s w r : Prop) := p=«rabbi-meir» ∧ (s ∧ (r → ¬w))

theorem distinction (s w r : Prop) (x : hands «rabbi-meir» s w r) (a : r) : ¬(s ↔ w) ∧ ¬w := by
  unfold hands at *
  grind

theorem reverse (s r : Prop) : (hands «rabbi-meir» s True r ∧ hands «rabbi-meir» s False r) ↔ s ∧ ¬r := by
  unfold hands at *
  grind

end Talmud.WifeRedemption
