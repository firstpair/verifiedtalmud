import VerifiedTalmud.Catalog

namespace Talmud.RemovalOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (a r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a<r)

theorem exclusion (a r b : Nat) (h : order «rabbi-yochanan-b-napacha» a r) (x : b≤a) : b<r ∧ ¬(r≤b) := by
  unfold order at *
  grind

theorem separate (a r f : Nat) (h : order «rabbi-yochanan-b-napacha» a r) (y : f<r) (k : a≤f) : a+1≤r ∧ (f=a ∨ a+2≤r) := by
  unfold order at *
  grind

end Talmud.RemovalOrder
