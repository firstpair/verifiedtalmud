import VerifiedTalmud.Catalog

namespace Talmud.ArgovCities
open Catalog
set_option autoImplicit false

def walled (p : Person) (n x s : Nat) := p=«rabbi-yishmael-b-yose» ∧ (x≤n ∧ x≤60 ∧ s=60-x)

theorem omitted (n x s : Nat) (h : walled «rabbi-yishmael-b-yose» n x s) (k : n<60) : 0<s ∧ 60≤s+n := by
  unfold walled at *
  grind

theorem nine (x s : Nat) (h : walled «rabbi-yishmael-b-yose» 9 x s) : 51≤s ∧ (s=51 ↔ x=9) := by
  unfold walled at *
  grind

end Talmud.ArgovCities
