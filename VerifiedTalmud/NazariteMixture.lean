import VerifiedTalmud.Catalog

namespace Talmud.NazariteMixture
open Catalog
set_option autoImplicit false

def joins (p : Person) (n l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ n ∨ p=«zeiri» ∧ (n ∨ l)

theorem extra (n l : Prop) : joins «zeiri» n l ∧ ¬joins «rabbi-yochanan-b-napacha» n l ↔ l ∧ ¬n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «zeiri» := by decide
  unfold joins at *
  grind

theorem amount (a b t : Nat) (x : a<t) : joins «zeiri» False True ∧ (a+b≥t ↔ b≥t-a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «zeiri» := by decide
  unfold joins at *
  grind

end Talmud.NazariteMixture
