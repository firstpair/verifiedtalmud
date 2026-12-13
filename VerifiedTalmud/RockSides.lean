import VerifiedTalmud.Catalog

namespace Talmud.RockSides
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:6:9.
MODELING: Compare Jonathan ben Yose’s two stated examples with length ten. No rule interpolated for intermediate widths. -/

def examples (width : Nat) (sides : Nat) := (width=4 ∧ sides=2) ∨ (width=10 ∧ sides=4)

theorem additionalAccess (width : Nat) (sides : Nat) : examples width sides → (sides>2 ↔ width=10 ∧ sides=4) := by
  unfold examples at *
  grind

theorem discreteRelation (width : Nat) (sides : Nat) : examples width sides → 3*sides=width+2 := by
  unfold examples at *
  grind

end Talmud.RockSides
