import VerifiedTalmud.Catalog

namespace Talmud.PositiveOaths
open Catalog
set_option autoImplicit false

def kept (speaker : Person) (n p : Nat) := if speaker=«rabbi-yochanan-b-napacha» then n+2*p else p

theorem unmet (a b : Nat) : kept «rabbi-yochanan-b-napacha» a b-kept «rabbi-shimon-b-lakish» a b=a+b := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [kept,h]
  omega

theorem recover (a b x y : Nat) (n : a+b=x+y) : kept «rabbi-yochanan-b-napacha» a b=kept «rabbi-yochanan-b-napacha» x y ↔ a=x ∧ b=y := by
  unfold kept at *
  grind

end Talmud.PositiveOaths
