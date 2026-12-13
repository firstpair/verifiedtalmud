import VerifiedTalmud.Catalog

namespace Talmud.PairedPlacenta
open Catalog
set_option autoImplicit false

def concern (p : Person) (f a : Prop) := (p=«rabbi-elazar-b-pedat» ∧ (¬f ∨ ¬a)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ ¬f)

theorem dispute (f a : Prop) : (concern «rabbi-elazar-b-pedat» f a ∧ ¬concern «rabbi-yochanan-b-napacha» f a) ↔ f ∧ ¬a := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold concern at *
  grind

theorem attachment (f a : Prop) (h : a → f) (x : ¬concern «rabbi-elazar-b-pedat» f a) : f ∧ a ∧ ¬concern «rabbi-yochanan-b-napacha» f a := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold concern at *
  grind

end Talmud.PairedPlacenta
