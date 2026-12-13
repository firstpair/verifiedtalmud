import VerifiedTalmud.Catalog

namespace Talmud.EighthDesignation
open Catalog
set_option autoImplicit false

def designation (p : Person) (s b : Nat) := (p=«rav» ∧ s=7 ∧ b=8) ∨ (p=«rabbi-yochanan-b-napacha» ∧ s=8 ∧ b=8)

theorem common (s b : Nat) (h : designation «rav» s b ∨ designation «rabbi-yochanan-b-napacha» s b) : b=8 ∧ s≤b ∧ b≤s+1 := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold designation at *
  grind

theorem criterion (s b : Nat) (h : designation «rav» s b ∨ designation «rabbi-yochanan-b-napacha» s b) : (s=b ↔ designation «rabbi-yochanan-b-napacha» s b) ∧ (s<b ↔ designation «rav» s b) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold designation at *
  grind

end Talmud.EighthDesignation
