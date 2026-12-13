import VerifiedTalmud.Catalog

namespace Talmud.SabbathNoon
open Catalog
set_option autoImplicit false

def morning (p : Person) (t : Nat) := p=«rabbi-yose-b-chanina» ∧ (t<6)

theorem majority (t : Nat) (x : t≤12) : morning «rabbi-yose-b-chanina» t ↔ t<12-t := by
  unfold morning at *
  grind

theorem exact (t : Nat) (h : t≤12) : (¬morning «rabbi-yose-b-chanina» t ∧ ¬(12-t<t)) ↔ t=6 := by
  unfold morning at *
  grind

end Talmud.SabbathNoon
