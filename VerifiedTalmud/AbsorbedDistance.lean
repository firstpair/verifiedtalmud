import VerifiedTalmud.Catalog

namespace Talmud.AbsorbedDistance
open Catalog
set_option autoImplicit false

def curve (p : Person) (n v : Nat) := p=«rabbi-shimon-b-lakish» ∧ (2≤n ∧ v+2=n)

theorem five (v : Nat) (h : curve «rabbi-shimon-b-lakish» 5 v) : v=3 ∧ ¬ curve «rabbi-shimon-b-lakish» v 3 := by
  unfold curve at *
  grind

theorem preserve (n v m w : Nat) (x : curve «rabbi-shimon-b-lakish» n v) (y : curve «rabbi-shimon-b-lakish» m w) : (v<w ↔ n<m) ∧ w-v=m-n := by
  unfold curve at *
  grind

end Talmud.AbsorbedDistance
