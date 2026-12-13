import VerifiedTalmud.Catalog

namespace Talmud.JobMotive
open Catalog
set_option autoImplicit false

def motive (p : Person) (f l : Prop) := p=«rabban-yochanan-b-zakkai» ∧ f ∧ ¬l ∨ p=«rabbi-yehoshua-b-hananyah» ∧ l

theorem opposition (f l : Prop) (x : motive «rabban-yochanan-b-zakkai» f l) : ¬motive «rabbi-yehoshua-b-hananyah» f l ∧ motive «rabbi-yehoshua-b-hananyah» f True := by
  have distinct : «rabban-yochanan-b-zakkai» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold motive at *
  grind

theorem overlap (f : Prop) : motive «rabbi-yehoshua-b-hananyah» f True ∧ ¬motive «rabban-yochanan-b-zakkai» f True := by
  have distinct : «rabban-yochanan-b-zakkai» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold motive at *
  grind

end Talmud.JobMotive
