import VerifiedTalmud.Catalog

namespace Talmud.IntentRoles
open Catalog
set_option autoImplicit false

def effective (p : Person) (r m i : Prop) := p=«rabbi-abba» ∧ (i ∨ (r ∧ m))

theorem split (m i : Prop) : (effective «rabbi-abba» True m i ∧ ¬effective «rabbi-abba» False m i) ↔ m ∧ ¬i := by
  unfold effective at *
  grind

theorem ordinary (r i : Prop) : (effective «rabbi-abba» r True i ∧ ¬effective «rabbi-abba» r False i) ↔ r ∧ ¬i := by
  unfold effective at *
  grind

end Talmud.IntentRoles
