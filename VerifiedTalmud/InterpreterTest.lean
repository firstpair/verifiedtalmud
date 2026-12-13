import VerifiedTalmud.Catalog

namespace Talmud.InterpreterTest
open Catalog
set_option autoImplicit false

def languages (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ n≥70

theorem ordinary (n : Nat) (h : languages «rabbi-yochanan-b-napacha» n) (a : n≤70) : n=70 ∧ ¬languages «rabbi-yochanan-b-napacha» (n-1) := by
  unfold languages at *
  grind

theorem distinguish (n m : Nat) (a : languages «rabbi-yochanan-b-napacha» n) (b : languages «rabbi-yochanan-b-napacha» m) (h : n≤70 ∧ m≤70) : n=m ∧ ¬(n>m) := by
  unfold languages at *
  grind

end Talmud.InterpreterTest
