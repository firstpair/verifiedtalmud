import VerifiedTalmud.Catalog

namespace Talmud.RelativeDelivery
open Catalog
set_option autoImplicit false

def closer (p : Person) (her him : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ her < him

theorem translate (a b offset : Nat) :
    closer «rabbi-yochanan-b-napacha» (a+offset) (b+offset) ↔ closer «rabbi-yochanan-b-napacha» a b := by
  unfold closer at *
  grind

theorem midpoint (a b : Nat) :
    ¬closer «rabbi-yochanan-b-napacha» a b ∧ ¬closer «rabbi-yochanan-b-napacha» b a ↔ a = b := by
  unfold closer at *
  grind

end Talmud.RelativeDelivery
