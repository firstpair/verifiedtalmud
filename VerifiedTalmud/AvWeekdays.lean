import VerifiedTalmud.Catalog

namespace Talmud.AvWeekdays
open Catalog
set_option autoImplicit false

def counts (p : Person) (m : Prop) (a y : Nat) := p=«rabbi-yose-b-chalafta» ∧ ((m ∧ a=3 ∨ ¬m ∧ a=1) ∧ y=3)

theorem gap (m : Prop) (a y : Nat) (x : counts «rabbi-yose-b-chalafta» m a y) : (y-a=2 ↔ ¬m) ∧ a≤y := by
  unfold counts at *
  grind

theorem pair (a y b z : Nat) (x : counts «rabbi-yose-b-chalafta» True a y) (h : counts «rabbi-yose-b-chalafta» False b z) : y+z=a+b+2 ∧ y=a := by
  unfold counts at *
  grind

end Talmud.AvWeekdays
