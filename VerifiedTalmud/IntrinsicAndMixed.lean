import VerifiedTalmud.Catalog

namespace Talmud.IntrinsicAndMixed
open Catalog
set_option autoImplicit false

def route (p : Person) (i m c : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (c ↔ i ∨ m)

theorem possible (m : Prop) : (route «rabbi-yehoshua-b-hananyah» True m True ∧ route «rabbi-yehoshua-b-hananyah» False m True) ↔ m := by
  unfold route at *
  grind

theorem decisive (i c : Prop) (x : route «rabbi-yehoshua-b-hananyah» i False c) : (c ↔ i) ∧ ¬(route «rabbi-yehoshua-b-hananyah» (¬i) False c) := by
  unfold route at *
  grind

end Talmud.IntrinsicAndMixed
