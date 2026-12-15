import VerifiedTalmud.Catalog
/-! 29b:13. For the Paschal and sin offerings, distinguish slaughter from the subsequent blood rites. In these two patterns the other stage has the time defect. Include the third case in which both stages have the wrong designation. The complement concerns only this defect. -/
namespace Talmud.TheThreePatternsOfImproperDesignation
open Catalog

def words : List String := ["הפסח", "והחטאת", "ששחטן", "שלא", "לשמן", "וקבל", "והלך", "וזרק", "חוץ", "לזמנו", "או", "ששחט", "חוץ", "לזמנו", "קיבל", "והלך", "וזרק", "שלא", "לשמן", "או", "ששחט", "וקבל", "והלך", "וזרק", "דמן", "שלא", "לשמן", "זהו", "שלא", "קרב", "המתיר", "כמצותו"]

abbrev improper (firstWrong laterWrong : Bool) := firstWrong || laterWrong

theorem textualCase  :
    ((words.drop 2).take 8 = ["ששחטן", "שלא", "לשמן", "וקבל", "והלך", "וזרק", "חוץ", "לזמנו"] ∧
     (words.drop 10).take 9 = ["או", "ששחט", "חוץ", "לזמנו", "קיבל", "והלך", "וזרק", "שלא", "לשמן"]) ∧
    (improper true false = true ∧ improper false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 8 = ["או", "ששחט", "וקבל", "והלך", "וזרק", "דמן", "שלא", "לשמן"] ∧
     (words.drop 27).take 5 = ["זהו", "שלא", "קרב", "המתיר", "כמצותו"]) ∧
    (improper a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheThreePatternsOfImproperDesignation
