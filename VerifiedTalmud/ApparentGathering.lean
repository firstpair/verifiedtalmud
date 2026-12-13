import VerifiedTalmud.Catalog

namespace Talmud.ApparentGathering
open Catalog
set_option autoImplicit false

def gathering (p : Person) (m a l : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((l ↔ m ∧ a))

theorem distinguish (m a : Prop) : (gathering «rabbi-yehoshua-b-hananyah» m a True ∧ gathering «rabbi-yehoshua-b-hananyah» m False False) ↔ m ∧ a := by
  unfold gathering at *
  grind

theorem noInference (m : Prop) : (gathering «rabbi-yehoshua-b-hananyah» m True True ∧ gathering «rabbi-yehoshua-b-hananyah» m False False) ↔ m := by
  unfold gathering at *
  grind

end Talmud.ApparentGathering
