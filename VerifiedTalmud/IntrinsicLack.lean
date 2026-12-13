import VerifiedTalmud.Catalog

namespace Talmud.IntrinsicLack
open Catalog
set_option autoImplicit false

def retain (p : Person) (f a : Prop) := (p=«rabbi-yehoshua-b-hananyah» ∧ f) ∨ (p=«rabban-gamliel» ∧ a)

theorem compare (f a : Prop) (x : f → a) (y : retain «rabbi-yehoshua-b-hananyah» f a) : retain «rabban-gamliel» f a ∧ ¬retain «rabban-gamliel» f (¬a) := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold retain at *
  grind

theorem gap (f a : Prop) : (retain «rabban-gamliel» f a ∧ ¬retain «rabbi-yehoshua-b-hananyah» f a) ↔ a ∧ ¬f := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold retain at *
  grind

end Talmud.IntrinsicLack
