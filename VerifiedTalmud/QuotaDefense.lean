import VerifiedTalmud.Catalog

namespace Talmud.QuotaDefense
open Catalog
set_option autoImplicit false

def similar (p : Person) (u q : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (u ∧ ¬q)

theorem limit (u : Prop) : ¬ similar «rabbi-yehoshua-b-hananyah» u True ∧ (similar «rabbi-yehoshua-b-hananyah» u False ↔ u) := by
  unfold similar at *
  grind

theorem both (u q : Prop) : (¬ similar «rabbi-yehoshua-b-hananyah» u q ∧ similar «rabbi-yehoshua-b-hananyah» True q) ↔ ¬u ∧ ¬q := by
  unfold similar at *
  grind

end Talmud.QuotaDefense
