import VerifiedTalmud.Catalog

namespace Talmud.BasketUses
open Catalog
set_option autoImplicit false

def reports (p : Person) (u a b : Prop) := p=«rabbi-nehemiyah» ∧ (a ∧ (b ↔ u))

theorem distinguish (u a b : Prop) (x : reports «rabbi-nehemiyah» u a b) : (a ∧ ¬b ↔ ¬u) ∧ (b → a) := by
  unfold reports at *
  grind

theorem common (u : Prop) : reports «rabbi-nehemiyah» u True True ↔ ¬reports «rabbi-nehemiyah» (¬u) True True := by
  unfold reports at *
  grind

end Talmud.BasketUses
