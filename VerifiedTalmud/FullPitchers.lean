import VerifiedTalmud.Catalog

namespace Talmud.FullPitchers
open Catalog
set_option autoImplicit false

def trust (p : Person) (f l : Prop) := ¬l ∧ (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish» ∧ ¬f)

theorem divide (f l : Prop) : (trust «rabbi-yochanan-b-napacha» f l ∧ ¬trust «rabbi-shimon-b-lakish» f l) ↔ f ∧ ¬l := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold trust at *
  grind

theorem content (f : Prop) : trust «rabbi-yochanan-b-napacha» f False ∧ ¬trust «rabbi-yochanan-b-napacha» f True ∧ ¬trust «rabbi-shimon-b-lakish» f True := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold trust at *
  grind

end Talmud.FullPitchers
