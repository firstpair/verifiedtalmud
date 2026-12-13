import VerifiedTalmud.Catalog

namespace Talmud.ReturnClassCounts
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:2:7.
MODELING: Compare the three reported counts, taking ten as reference and nine for Gamliel’s joint position. No reconstruction of disputed classes. -/

def middle (p : Person) (classes : Nat) (shortfall : Nat) := p=«rabban-gamliel» ∧ classes=9 ∧ classes+shortfall=10

theorem midpoint (classes : Nat) (shortfall : Nat) : middle «rabban-gamliel» classes shortfall → shortfall=classes-8 ∧ 2*classes=8+10 := by
  unfold middle at *
  grind

theorem separatingCutoff (classes : Nat) (shortfall : Nat) (threshold : Nat) : middle «rabban-gamliel» classes shortfall → (8<threshold ∧ classes<threshold ∧ threshold≤10 ↔ threshold=10) := by
  unfold middle at *
  grind

end Talmud.ReturnClassCounts
