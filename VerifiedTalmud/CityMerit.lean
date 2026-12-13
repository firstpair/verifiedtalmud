import VerifiedTalmud.Catalog

namespace Talmud.CityMerit
open Catalog
set_option autoImplicit false

def redeemed (p : Person) (n f z : Nat) := 1≤n ∧ 2≤f ∧ (p=«rabbi-shimon-b-lakish» ∧ z=3 ∨ p=«rabbi-yochanan-b-napacha» ∧ z=n+f)

theorem agreement (n f z : Nat) (x : redeemed «rabbi-shimon-b-lakish» n f z) : (redeemed «rabbi-yochanan-b-napacha» n f z ↔ n=1 ∧ f=2) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold redeemed at *
  grind

theorem extension (n f z u : Nat) (x : redeemed «rabbi-shimon-b-lakish» n f z) (y : redeemed «rabbi-yochanan-b-napacha» n f u) : u-z=(n-1)+(f-2) ∧ z≤u := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold redeemed at *
  grind

end Talmud.CityMerit
