import VerifiedTalmud.Catalog

namespace Talmud.RibAlignment
open Catalog
set_option autoImplicit false

def sides (p : Person) (n a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤n ∧ b≤n ∧ 2*a>n ∧ 2*b>n)

theorem overlap (n a b : Nat) (x : sides «rabbi-yochanan-b-napacha» n a b) : n<a+b ∧ 0<a+b-n := by
  unfold sides at *
  grind

theorem even (k a b : Nat) (x : sides «rabbi-yochanan-b-napacha» (2*k) a b) : 2*k+2≤a+b ∧ k+1≤a ∧ k+1≤b := by
  unfold sides at *
  grind

end Talmud.RibAlignment
