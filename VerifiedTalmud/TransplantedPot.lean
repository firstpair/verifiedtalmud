import VerifiedTalmud.Catalog

namespace Talmud.TransplantedPot
open Catalog
set_option autoImplicit false

def threshold (p : Person) (v r : Prop) (b g : Nat) := p=«rava» ∧ (v ∧ r ∨ ¬v ∧ b≤200*g)

theorem different (b g : Nat) : threshold «rava» True True b g ∧ ¬threshold «rava» False True b g ↔ 200*g<b := by
  unfold threshold at *
  grind

theorem addition (b g k : Nat) (x : ¬threshold «rava» False True b g) : threshold «rava» False True b (g+k) ↔ b-200*g≤200*k := by
  unfold threshold at *
  grind

end Talmud.TransplantedPot
