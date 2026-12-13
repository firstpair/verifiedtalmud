import VerifiedTalmud.Catalog

namespace Talmud.ColorEvidence
open Catalog
set_option autoImplicit false

def comparison (p : Person) (s c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ ¬c)

theorem block (s c : Prop) (x : comparison «rabbi-yochanan-b-napacha» s c) : ¬(s → c) ∧ ¬(s ↔ c) := by
  unfold comparison at *
  grind

theorem missing (s c b : Prop) (x : comparison «rabbi-yochanan-b-napacha» s c) (h : s ∧ b → c) : ¬b ∧ ¬(s → b) := by
  unfold comparison at *
  grind

end Talmud.ColorEvidence
