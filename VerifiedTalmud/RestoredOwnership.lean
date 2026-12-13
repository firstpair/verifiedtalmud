import VerifiedTalmud.Catalog

namespace Talmud.RestoredOwnership
open Catalog
set_option autoImplicit false

def returnStatus (p : Person) (b r : Prop) := p=«sumkhos» ∧ (b ∧ ¬r)

theorem reset (b r : Prop) : (b ∧ ¬returnStatus «sumkhos» b r) ↔ b ∧ r := by
  unfold returnStatus at *
  grind

theorem nothing (b r : Prop) (x : ¬b) : ¬returnStatus «sumkhos» b r ∧ ¬(b ∧ ¬returnStatus «sumkhos» b r) := by
  unfold returnStatus at *
  grind

end Talmud.RestoredOwnership
