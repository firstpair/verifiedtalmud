import VerifiedTalmud.Catalog

namespace Talmud.EntrantsCount
open Catalog
set_option autoImplicit false

def major (p : Person) (a b : Nat) := p=«rabbi-shimon-b-lakish» ∧ (b<a)

theorem combine (a b c d : Nat) (x : major «rabbi-shimon-b-lakish» a b) (y : major «rabbi-shimon-b-lakish» c d) : major «rabbi-shimon-b-lakish» (a+c) (b+d) ∧ b+d+2≤a+c := by
  unfold major at *
  grind

theorem offset (a b c d : Nat) (x : major «rabbi-shimon-b-lakish» a b) (y : c≤d) : major «rabbi-shimon-b-lakish» (a+c) (b+d) ↔ d-c<a-b := by
  unfold major at *
  grind

end Talmud.EntrantsCount
