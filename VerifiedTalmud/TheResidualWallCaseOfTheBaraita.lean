import VerifiedTalmud.Catalog
/-! 12b:1. Model presence by positive width in a common unit, following the aligned explanation. No minimum legal width is inferred. Compare positive remnants on both sides with a single remnant of equal total width. -/
namespace Talmud.TheResidualWallCaseOfTheBaraita
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "דאית", "ליה", "גידודי:"]

abbrev twoSides (left right : Nat) := 0 < left ∧ 0 < right

theorem textualCase (l r : Nat) :
    ((words.drop 0).take 6 = ["הכא", "במאי", "עסקינן", "דאית", "ליה", "גידודי:"]) ∧
    (twoSides l r ↔ 0 < min l r) := by
  refine ⟨by decide, ?_⟩
  unfold twoSides
  omega

theorem consequence (l r : Nat) :
    ((words.drop 3).take 3 = ["דאית", "ליה", "גידודי:"]) ∧
    (twoSides l r → ¬ twoSides (l+r) 0 ∧ ¬ twoSides 0 (l+r)) := by
  refine ⟨by decide, ?_⟩
  unfold twoSides
  omega

end Talmud.TheResidualWallCaseOfTheBaraita
