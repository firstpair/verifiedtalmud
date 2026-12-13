import VerifiedTalmud.Catalog

namespace Talmud.TefillinOrder
open Catalog
set_option autoImplicit false

def sequence (p : Person) (t s r : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ t<s ∧ s<r) ∨ (p=«rav» ∧ s<t ∧ t<r)

theorem final (t s r : Nat) (x : sequence «rabbi-yochanan-b-napacha» t s r ∨ sequence «rav» t s r) : t<r ∧ s<r ∧ t≠s := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold sequence at *
  grind

theorem exchange (t s r : Nat) : sequence «rabbi-yochanan-b-napacha» t s r ↔ sequence «rav» s t r := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold sequence at *
  grind

end Talmud.TefillinOrder
