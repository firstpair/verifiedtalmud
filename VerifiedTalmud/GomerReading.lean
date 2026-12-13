import VerifiedTalmud.Catalog

namespace Talmud.GomerReading
open Catalog
set_option autoImplicit false

def completion (p : Person) (t r : Nat) (a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ r=0 ∧ 0<t)

theorem loss (t r : Nat) (a : Prop) (x : completion «rabbi-yochanan-b-napacha» t r a) : t-r=t ∧ t>r := by
  unfold completion at *
  grind

theorem counterexample (t : Nat) (h : 0<t) : completion «rabbi-yochanan-b-napacha» t 0 True ∧ ¬completion «rabbi-yochanan-b-napacha» t t True := by
  unfold completion at *
  grind

end Talmud.GomerReading
