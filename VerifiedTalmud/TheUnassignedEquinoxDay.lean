import VerifiedTalmud.Catalog
/-! 13b:1. Use integer day labels. One convention starts the new season on the boundary day and the other ends the old season there. Exhibit both assignments with opposite views in each and a different first opinion. -/
namespace Talmud.TheUnassignedEquinoxDay
open Catalog

def words : List String := ["איכא", "בינייהו", "יום", "תקופה", "מתחיל", "ויום", "תקופה", "גומר", "ולא", "מסיימי"]

abbrev newSeason63 (begins : Bool) (day boundary : Nat) := if begins then boundary ≤ day else boundary < day
abbrev assignment63 (first : Bool) := (first,!first)

theorem textualCase (d b : Nat) :
    ((words.drop 2).take 6 = ["יום", "תקופה", "מתחיל", "ויום", "תקופה", "גומר"]) ∧
    ((newSeason63 true d b ∧ ¬ newSeason63 false d b) ↔ d = b) := by
  refine ⟨by decide, ?_⟩
  simp [newSeason63] <;> omega

theorem consequence  :
    ((words.drop 8).take 2 = ["ולא", "מסיימי"]) ∧
    ((assignment63 true).1 ≠ (assignment63 true).2 ∧ (assignment63 false).1 ≠ (assignment63 false).2 ∧ (assignment63 true).1 ≠ (assignment63 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnassignedEquinoxDay
