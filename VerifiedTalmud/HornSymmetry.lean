import VerifiedTalmud.Catalog

namespace Talmud.HornSymmetry
open Catalog
set_option autoImplicit false

def rate (p : Person) (d x : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 2*x=d

theorem equal (d x y : Nat) (a : rate «rabbi-yochanan-b-napacha» d x) (b : rate «rabbi-yochanan-b-napacha» d y) : x=y ∧ (x=0 ↔ d=0) := by
  unfold rate at *
  grind

theorem reject (d x : Nat) (a : rate «rabbi-yochanan-b-napacha» d x) : ¬rate «rabbi-yochanan-b-napacha» d 0 ↔ 0<x := by
  unfold rate at *
  grind

end Talmud.HornSymmetry
