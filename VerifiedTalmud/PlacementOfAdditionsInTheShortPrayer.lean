import VerifiedTalmud.Catalog
/-! 29a:20–21. Model only the confusion discussed in the reply. An insertion near the beginning gives a case with an addition and no such concern. The reply locates the rain request in the middle. Within these two positions, moving an actual addition changes the assessment. -/
namespace Talmud.PlacementOfAdditionsInTheShortPrayer
open Catalog

def paragraph20 : List String := ["אתי", "לאטרודי", "אי", "הכי", "הבדלה", "בחונן", "הדעת", "נמי", "אתי", "לאטרודי"]
def paragraph21 : List String := ["אמרי", "התם", "כיון", "דאתיא", "בתחלת", "צלותא", "לא", "מטריד", "הכא", "כיון", "דאתיא", "באמצע", "צלותא", "מטריד"]

def words : List String := paragraph20 ++ paragraph21
abbrev risk153 (addition middle : Bool) := addition && middle

theorem textualCase  :
    ((words.drop 4).take 6 = ["הבדלה", "בחונן", "הדעת", "נמי", "אתי", "לאטרודי"] ∧
     (words.drop 14).take 4 = ["בתחלת", "צלותא", "לא", "מטריד"]) ∧
    (risk153 true false = false ∧ ¬ (∀ m, risk153 true m = true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 6 = ["הכא", "כיון", "דאתיא", "באמצע", "צלותא", "מטריד"]) ∧
    (risk153 a true ≠ risk153 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PlacementOfAdditionsInTheShortPrayer
