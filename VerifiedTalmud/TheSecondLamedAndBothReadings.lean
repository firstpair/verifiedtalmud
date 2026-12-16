import VerifiedTalmud.Catalog
/-! 66b:1. Compare the form proposed at the end of 66a with the actual word on 66b. The longer form contains an additional lamed. The exposition retains both the sacred and judicial objects of the prohibition. The count records the interpretation supplied by the passage. -/
namespace Talmud.TheSecondLamedAndBothReadings
open Catalog

def words : List String := ["מאי", "לא", "תקלל", "ש\"מ", "תרתי:"]

abbrev lameds228 (s : String) := (s.toList.filter (fun c => c == 'ל')).length
abbrev objects228 := ["God","judge"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["מאי", "לא", "תקלל"]) ∧
    (lameds228 "תקל" = 1 ∧ lameds228 "תקלל" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["ש\"מ", "תרתי:"]) ∧
    ("God" ∈ objects228 ∧ "judge" ∈ objects228 ∧ objects228.length = lameds228 "תקלל") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSecondLamedAndBothReadings
