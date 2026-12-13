import VerifiedTalmud.Catalog

namespace Talmud.WorshipCounts
open Catalog
set_option autoImplicit false

def count (p : Person) (n : Nat) := (p=«rabbi-zakkai» ∧ n=3) ∨ (p=«rabbi-yochanan-b-napacha» ∧ n=1)

theorem difference (a b : Nat) (h : count «rabbi-zakkai» a) (k : count «rabbi-yochanan-b-napacha» b) : a=b+2 ∧ a=3*b := by
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold count at *
  grind

theorem intermediate (n : Nat) (h : count «rabbi-zakkai» n ∨ count «rabbi-yochanan-b-napacha» n) : n≠2 ∧ (n>1 ↔ count «rabbi-zakkai» n) := by
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold count at *
  grind

end Talmud.WorshipCounts
