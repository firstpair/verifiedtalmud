import VerifiedTalmud.Catalog

namespace Talmud.TwoSeasons
open Catalog
set_option autoImplicit false

def successful (p : Person) (e l : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (e ∨ l)

theorem hedge (e l : Prop) : (successful «rabbi-yehoshua-b-hananyah» e l ∧ ¬e) ↔ l ∧ ¬e := by
  unfold successful at *
  grind

theorem noDominance : (successful «rabbi-yehoshua-b-hananyah» False True ∧ successful «rabbi-yehoshua-b-hananyah» True False) ∧ ¬ successful «rabbi-yehoshua-b-hananyah» False False ∧ successful «rabbi-yehoshua-b-hananyah» True True := by
  unfold successful at *
  grind

end Talmud.TwoSeasons
