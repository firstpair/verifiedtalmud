import VerifiedTalmud.Catalog

namespace Talmud.InterruptedCubits
open Catalog
set_option autoImplicit false

def mid (p : Person) (a b c : Nat) := p=«rabbah-b-nachmani» ∧ a<4 ∧ 4≤a+b ∧ 0<c

theorem position (a b c : Nat) (h : mid «rabbah-b-nachmani» a b c) : a+b+c>4 ∧ 0<4-a ∧ 4-a≤b := by
  unfold mid at *
  grind

theorem redistribute (a b c : Nat) (h : mid «rabbah-b-nachmani» a b c) (d : Nat) (x : d≤b) : mid «rabbah-b-nachmani» a (b-d) (c+d) ↔ d≤a+b-4 := by
  unfold mid at *
  grind

end Talmud.InterruptedCubits
