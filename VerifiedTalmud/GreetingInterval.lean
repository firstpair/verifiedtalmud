import VerifiedTalmud.Catalog

namespace Talmud.GreetingInterval
open Catalog
set_option autoImplicit false

def fits (p : Person) (g a b : Nat) := p=«rabbi-shimon-b-lakish» ∧ a+b≤g

theorem room (g a b : Nat) (h : fits «rabbi-shimon-b-lakish» g a b) : a≤g ∧ b≤g-a ∧ (a=g → b=0) := by
  unfold fits at *
  grind

theorem combine (g a b c : Nat) (h : fits «rabbi-shimon-b-lakish» g a b) : fits «rabbi-shimon-b-lakish» g a (b+c) ↔ c≤g-(a+b) := by
  unfold fits at *
  grind

end Talmud.GreetingInterval
