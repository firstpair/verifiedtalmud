import VerifiedTalmud.Catalog

namespace Talmud.FastingMeasures
open Catalog
set_option autoImplicit false

def difference (p : Person) (o z d : Nat) := p=«rabbi-shimon-b-lakish» ∧ (o≤z ∧ z<d)

theorem witness (o d : Nat) : difference «rabbi-shimon-b-lakish» o o d ↔ o<d := by
  unfold difference at *
  grind

theorem increase (o z d k : Nat) (x : difference «rabbi-shimon-b-lakish» o z d) : ¬difference «rabbi-shimon-b-lakish» o (z+k) d ↔ d-z≤k := by
  unfold difference at *
  grind

end Talmud.FastingMeasures
