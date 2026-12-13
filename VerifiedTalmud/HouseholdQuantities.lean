import VerifiedTalmud.Catalog
/-! 3:9. Anonymous examples of household counts and measures on a festival. -/
namespace Talmud.HouseholdQuantities
open Catalog

inductive Good where | eggs | nuts | spices deriving DecidableEq
inductive UnitKind where | count | kelah deriving DecidableEq
def pairs : List (Good × UnitKind) := [(.eggs,.count),(.nuts,.count),(.spices,.kelah)]
theorem unique (g : Good) (a b : UnitKind) (x : (g,a) ∈ pairs) (y : (g,b) ∈ pairs) : a = b := by
  simp [pairs] at *; grind
theorem reverse (g : Good) : (g,.kelah) ∈ pairs ↔ g = .spices := by cases g <;> decide

end Talmud.HouseholdQuantities
