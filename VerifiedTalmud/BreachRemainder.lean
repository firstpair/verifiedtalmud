import VerifiedTalmud.Catalog

namespace Talmud.BreachRemainder
open Catalog
set_option autoImplicit false

def roof (p : Person) (d : Nat) (v : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((v ↔ d<4))

theorem edge (d k : Nat) (x : roof «rabbi-yishmael-b-yose» d True) : (roof «rabbi-yishmael-b-yose» (d+k) False ↔ 4-d≤k) ∧ d≤3 := by
  unfold roof at *
  grind

theorem reduction (d k : Nat) (x : roof «rabbi-yishmael-b-yose» d False) : (roof «rabbi-yishmael-b-yose» (d-k) True ↔ d-4<k) ∧ ¬roof «rabbi-yishmael-b-yose» (d-(d-4)) True := by
  unfold roof at *
  grind

end Talmud.BreachRemainder
