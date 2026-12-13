import VerifiedTalmud.Catalog

namespace Talmud.EqualTrumpets
open Catalog
set_option autoImplicit false

def priority (p : Person) (f s : Prop) := (p=«rav» ∧ ¬f ∧ s) ∨ (p=«rabbi-yochanan-b-napacha» ∧ f ∧ ¬s)

theorem unique (f s : Prop) : (priority «rav» f s ∨ priority «rabbi-yochanan-b-napacha» f s) ↔ ¬(f ↔ s) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold priority at *
  grind

theorem swap (f s : Prop) : (priority «rav» f s ↔ priority «rabbi-yochanan-b-napacha» s f) ∧ ¬(priority «rav» f s ∧ priority «rabbi-yochanan-b-napacha» f s) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold priority at *
  grind

end Talmud.EqualTrumpets
