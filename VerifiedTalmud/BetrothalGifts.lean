import VerifiedTalmud.Catalog

namespace Talmud.BetrothalGifts
open Catalog
set_option autoImplicit false

def restrictive (p : Person) (unit amount : Nat) (laterAct : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ amount < unit ∧ laterAct

theorem split (u a b : Nat) (h : a+b = u) (act : Prop) :
    (restrictive «rabbi-yochanan-b-napacha» u a act ∧ restrictive «rabbi-yochanan-b-napacha» u b act) ↔
      0 < a ∧ 0 < b ∧ act := by
  unfold restrictive at *
  grind

theorem shortfall (u a b : Nat) (h : a+b < 2*u) (act : Prop) :
    (restrictive «rabbi-yochanan-b-napacha» u a act ∨ restrictive «rabbi-yochanan-b-napacha» u b act) ↔ act := by
  unfold restrictive at *
  grind

end Talmud.BetrothalGifts
