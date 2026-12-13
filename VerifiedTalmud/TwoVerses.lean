import VerifiedTalmud.Catalog

namespace Talmud.TwoVerses
open Catalog
set_option autoImplicit false

def proof (p : Person) (m b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ∨ m)

theorem gap (m b : Prop) : (proof «rabbi-yochanan-b-napacha» m b ∧ ¬(m ∧ b)) ↔ (m ↔ ¬b) := by
  unfold proof at *
  grind

theorem isolate (m b : Prop) (x : proof «rabbi-yochanan-b-napacha» m b) (y : ¬m) : b ∧ ¬(m ∧ b) := by
  unfold proof at *
  grind

end Talmud.TwoVerses
