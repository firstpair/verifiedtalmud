import VerifiedTalmud.Catalog

namespace Talmud.PearlTask
open Catalog
set_option autoImplicit false

def explains (p : Person) (c n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ c ∨ p=«rava» ∧ n

theorem distinct (c n : Prop) : ¬(explains «rabbi-yochanan-b-napacha» c n ↔ explains «rava» c n) ↔ ¬(c ↔ n) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rava» := by decide
  unfold explains at *
  grind

theorem alone (c n : Prop) (x : explains «rabbi-yochanan-b-napacha» c n ∨ explains «rava» c n) : (¬explains «rabbi-yochanan-b-napacha» c n → n) ∧ (¬explains «rava» c n → c) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rava» := by decide
  unfold explains at *
  grind

end Talmud.PearlTask
