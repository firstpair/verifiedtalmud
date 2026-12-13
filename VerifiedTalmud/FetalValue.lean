import VerifiedTalmud.Catalog

namespace Talmud.FetalValue
open Catalog
set_option autoImplicit false

def inherent (p : Person) (sound : Nat) (blemished : Nat) :=
  if p = «bar-padda» then sound else if p = «rabbi-yochanan-b-napacha» then sound+blemished else 0

theorem gap (s b : Nat) : inherent «rabbi-yochanan-b-napacha» s b - inherent «bar-padda» s b = b ∧
    (inherent «rabbi-yochanan-b-napacha» s b = inherent «bar-padda» s b ↔ b = 0) := by
  have distinct : «bar-padda» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold inherent at *
  grind

theorem recover (s b x y : Nat) (h : inherent «rabbi-yochanan-b-napacha» s b = inherent «rabbi-yochanan-b-napacha» x y) :
    (inherent «bar-padda» s b < inherent «bar-padda» x y ↔ y < b) := by
  have distinct : «bar-padda» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold inherent at *
  grind

end Talmud.FetalValue
