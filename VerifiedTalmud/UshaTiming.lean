import VerifiedTalmud.Catalog

namespace Talmud.UshaTiming
open Catalog
set_option autoImplicit false

def decree (p : Person) (a u b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (b≥u ∧ a<u)

theorem time (a u b : Nat) (x : decree «rabbi-yochanan-b-napacha» a u b) : a<b ∧ ¬decree «rabbi-yochanan-b-napacha» b u a := by
  unfold decree at *
  grind

theorem bounds (a u b k : Nat) (x : decree «rabbi-yochanan-b-napacha» a u b) : (decree «rabbi-yochanan-b-napacha» (a+k) u b ↔ k<u-a) ∧ decree «rabbi-yochanan-b-napacha» a u (b+k) := by
  unfold decree at *
  grind

end Talmud.UshaTiming
