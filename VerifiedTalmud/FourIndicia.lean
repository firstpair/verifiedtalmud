import VerifiedTalmud.Catalog

namespace Talmud.FourIndicia
open Catalog
set_option autoImplicit false

def enough (p : Person) (n : Nat) :=
  (p = «rebbi-huna» ∧ n = 4) ∨ (p = «rabbi-yochanan-b-napacha» ∧ 0 < n)

theorem difference (n : Nat) (h : n ≤ 4) :
    enough «rabbi-yochanan-b-napacha» n ∧ ¬enough «rebbi-huna» n ↔ 1 ≤ n ∧ n ≤ 3 := by
  have d : «rebbi-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold enough
  grind

theorem complement (n : Nat) (h : n ≤ 4) :
    (enough «rabbi-yochanan-b-napacha» n ∧ ¬enough «rebbi-huna» n) ↔
    (enough «rabbi-yochanan-b-napacha» (4-n) ∧ ¬enough «rebbi-huna» (4-n)) := by
  rw [difference n h, difference (4-n) (by omega)]
  omega

end Talmud.FourIndicia
