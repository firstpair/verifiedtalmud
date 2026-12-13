import VerifiedTalmud.Catalog

namespace Talmud.RegionCourts
open Catalog
set_option autoImplicit false

def spread (p : Person) (a b c : Nat) := p=«rabbi-shimon-b-lakish» ∧ (a+b+c=3 ∧ a<3 ∧ b<3 ∧ c<3)

theorem third (a b c : Nat) (x : spread «rabbi-shimon-b-lakish» a b c) (h : 0<a ∧ 0<b) : c=0 ↔ a=2 ∨ b=2 := by
  unfold spread at *
  grind

theorem merge (a b c : Nat) (x : spread «rabbi-shimon-b-lakish» a b c) : spread «rabbi-shimon-b-lakish» (a+b) 0 c ↔ c>0 := by
  unfold spread at *
  grind

end Talmud.RegionCourts
