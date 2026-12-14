import VerifiedTalmud.Catalog

namespace Talmud.OverhangingBranches
open Catalog
set_option autoImplicit false

def classification (p : Person) (b r u : Prop) := p=«abaye» ∧ (r ∧ (u ↔ b))

theorem dispute (b r u : Prop) (x : classification «abaye» b r u) : (¬(r ↔ u) ↔ ¬b) ∧ (u → r) := by
  unfold classification at *
  grind

theorem locate (b c r u v : Prop) (x : classification «abaye» b r u) (y : classification «abaye» c r v) : (u ∧ ¬v ↔ b ∧ ¬c ∧ r) := by
  unfold classification at *
  grind

end Talmud.OverhangingBranches
