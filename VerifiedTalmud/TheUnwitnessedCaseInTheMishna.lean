import VerifiedTalmud.Catalog
/-! 81b:13. The predicate isolates the Mishnah’s stated category for confinement. The text presupposes a killing in addition to the evidentiary condition. -/
namespace Talmud.TheUnwitnessedCaseInTheMishna
open Catalog

def words : List String := ["מתני׳", "ההורג", "נפש", "שלא", "בעדים", "מכניסין", "אותו", "לכיפה", "ומאכילין", "אותו", "(ישעיהו", "ל,", "כ)", "לחם", "צר", "ומים", "לחץ:"]

abbrev case181 (killing witnesses : Bool) := killing && !witnesses

theorem textualCase (w : Bool) :
    ((words.drop 1).take 7 = ["ההורג", "נפש", "שלא", "בעדים", "מכניסין", "אותו", "לכיפה"]) ∧
    (case181 true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Bool) :
    ((words.drop 1).take 4 = ["ההורג", "נפש", "שלא", "בעדים"]) ∧
    (case181 k false = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheUnwitnessedCaseInTheMishna
