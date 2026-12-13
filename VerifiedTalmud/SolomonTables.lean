import VerifiedTalmud.Catalog

namespace Talmud.SolomonTables
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:3:3.
MODELING: Solomon’s ten additional tables, excluding Moses’s. Distinguish relative sides from northern eligibility and require every new table eligible for use on all of them. -/

def plan (p : Person) (right : Nat) (left : Nat) (north : Nat) (south : Nat) := p=«king-solomon» ∧ right=5 ∧ left=5 ∧ north+south=right+left

def allUsed (p : Person) (right : Nat) (left : Nat) (north : Nat) := p=«rabbi-yose-b-yehudah» ∧ north=right+left

theorem allUseRequiresNorth (right : Nat) (left : Nat) (north : Nat) (south : Nat) : plan «king-solomon» right left north south → (allUsed «rabbi-yose-b-yehudah» right left north ↔ south=0) := by
  unfold plan allUsed at *
  grind

theorem literalSplitImpossible (right : Nat) (left : Nat) (north : Nat) (south : Nat) : plan «king-solomon» right left north south → south=left → north=5 ∧ ¬allUsed «rabbi-yose-b-yehudah» right left north := by
  unfold plan allUsed at *
  grind

end Talmud.SolomonTables
