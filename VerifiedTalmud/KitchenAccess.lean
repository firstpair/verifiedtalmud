import VerifiedTalmud.Catalog

namespace Talmud.KitchenAccess
open Catalog
set_option autoImplicit false

def permitted (p : Person) (i o a : Prop) := p=«rabbi-yohanan-hasandlar» ∧ (¬i ∧ o ∧ a)

theorem delay (i o : Prop) : (permitted «rabbi-yohanan-hasandlar» i o True ∧ ¬permitted «rabbi-yohanan-hasandlar» i o False) ↔ ¬i ∧ o := by
  unfold permitted at *
  grind

theorem personal (i a : Prop) : (permitted «rabbi-yohanan-hasandlar» i True a ∧ ¬permitted «rabbi-yohanan-hasandlar» i False a) ↔ ¬i ∧ a := by
  unfold permitted at *
  grind

end Talmud.KitchenAccess
