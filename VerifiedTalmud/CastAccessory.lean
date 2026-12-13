import VerifiedTalmud.Catalog

namespace Talmud.CastAccessory
open Catalog
set_option autoImplicit false

def banned (p : Person) (gentile used : Prop) := p=«rav» ∧ (gentile ∨ used)

theorem distinguish (g u : Prop) : banned «rav» g u ∧ ¬banned «rav» (¬g) u ↔ g ∧ ¬u := by
  unfold banned at *
  grind

theorem same (g u : Prop) : (banned «rav» g u ↔ banned «rav» (¬g) u) ↔ u := by
  unfold banned at *
  grind

end Talmud.CastAccessory
