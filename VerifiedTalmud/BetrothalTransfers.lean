import VerifiedTalmud.Catalog

namespace Talmud.BetrothalTransfers
open Catalog
set_option autoImplicit false

def transfers (p : Person) (a b h d : Prop) := p=«rabbi-elazar-b-azaryah» ∧ ((h ↔ a) ∧ (d ↔ b) ∧ (a → b))

theorem asymmetry (a b h d : Prop) (x : transfers «rabbi-elazar-b-azaryah» a b h d) : (¬(h ↔ d) ↔ b ∧ ¬a) ∧ (h → d) := by
  unfold transfers at *
  grind

theorem indeterminacy (b : Prop) : (transfers «rabbi-elazar-b-azaryah» True b True True ∧ transfers «rabbi-elazar-b-azaryah» False b False True) ↔ b := by
  unfold transfers at *
  grind

end Talmud.BetrothalTransfers
