import VerifiedTalmud.Catalog

namespace Talmud.InwardRoute
open Catalog

/- SOURCE: Zevachim 15b:4.
MODELING: Rava distinguishes movement needed to approach the altar from unnecessary outward travel. Model direct inward and outward legs with distance measured in common units. -/

def inwardRoute (p : Person) (start : Nat) (finish : Nat) := p=rava ∧ (finish<start)

theorem criterion (start : Nat) (finish : Nat) : inwardRoute rava start finish ↔ 0<start-finish := by
  unfold inwardRoute at *
  grind

theorem consequence (start : Nat) (finish : Nat) (mid : Nat) (a : inwardRoute rava start mid) (b : inwardRoute rava mid finish) : inwardRoute rava start finish := by
  unfold inwardRoute at *
  grind

end Talmud.InwardRoute
