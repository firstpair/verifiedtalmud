import VerifiedTalmud.Catalog
/-! 12b:4–5. The flag says whether Hillel’s view. Permit. -/
namespace Talmud.ChallaToThePriestOnFestival
open Catalog

def paragraph4 : List String := ["מתני׳", "בש\"א", "אין", "מוליכין", "חלה", "ומתנות", "לכהן", "ביום", "טוב", "בין", "שהורמו", "מאמש", "בין", "שהורמו", "מהיום", "ובית", "הלל", "מתירין"]
def paragraph5 : List String := ["אמרו", "להם", "בית", "שמאי", "גזרה", "שוה", "חלה", "ומתנות", "מתנה", "לכהן", "ותרומה", "מתנה", "לכהן", "כשם", "שאין", "מוליכין", "את", "התרומה", "כך", "אין", "מוליכין", "את", "המתנות"]

def words : List String := paragraph4 ++ paragraph5
abbrev carry3984 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 1).take 8 = ["בש\"א", "אין", "מוליכין", "חלה", "ומתנות", "לכהן", "ביום", "טוב"]) ∧
    (carry3984 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["ובית", "הלל", "מתירין"]) ∧
    (carry3984 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallaToThePriestOnFestival
