import VerifiedTalmud.Catalog

namespace Talmud.ClosingPrayerRelief
open Catalog
set_option autoImplicit false

def parallel (p : Person) (o e : Prop) := (p=«rabban-gamliel» ∧ o ∧ ¬e) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ ¬o ∧ e)

theorem inverse (o e : Prop) : (parallel «rabban-gamliel» o e ∨ parallel «rabbi-yehoshua-b-hananyah» o e) ↔ (o ↔ ¬e) := by
  have distinct : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold parallel at *
  grind

theorem infer (o e : Prop) (h : parallel «rabban-gamliel» o e ∨ parallel «rabbi-yehoshua-b-hananyah» o e) : (¬e ↔ parallel «rabban-gamliel» o e) ∧ (e ↔ parallel «rabbi-yehoshua-b-hananyah» o e) := by
  have distinct : «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold parallel at *
  grind

end Talmud.ClosingPrayerRelief
