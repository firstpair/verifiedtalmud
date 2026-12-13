import VerifiedTalmud.Catalog

namespace Talmud.PaymentWarning
open Catalog
set_option autoImplicit false

def due (p : Person) (_warned unWarned : Nat) :=
  if p = «rabbi-yochanan-b-napacha» then unWarned else 0

theorem compatible (a b : Nat) :
    due «rabbi-yochanan-b-napacha» a b =
    due «rabbi-shimon-b-lakish» a b ↔ b = 0 := by
  simp [due,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem recover (a b n q : Nat) :
    a+b=n ∧ due «rabbi-yochanan-b-napacha» a b=q ↔ q≤n ∧ a=n-q ∧ b=q := by
  simp [due]
  omega

end Talmud.PaymentWarning
