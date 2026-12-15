import VerifiedTalmud.Catalog
/-! 5a:1–4. Model sufficiency of the smaller correction under the marker explanation, holding equivalence fixed and excluding erosion concerns. Represent the alternative explanations separately. Loss of either supporting premise blocks the smaller correction. -/
namespace Talmud.ThreeExplanationsForTheLowerMarker
open Catalog

def paragraph1 : List String := ["ומ\"ד", "ארבעה", "קסבר", "אסור", "להשתמש", "תחת", "הקורה"]
def paragraph2 : List String := ["לא", "דכולי", "עלמא", "קסברי", "מותר", "להשתמש", "תחת", "הקורה", "ובהא", "קא", "מיפלגי", "מר", "סבר", "קורה", "משום", "היכר", "ומר", "סבר", "קורה", "משום", "מחיצה"]
def paragraph3 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "קורה", "משום", "היכר", "והכא", "בהיכר", "של", "מטה", "ובהיכר", "של", "מעלה", "קא", "מיפלגי", "דמר", "סבר", "אמרינן", "היכר", "של", "מטה", "כהיכר", "של", "מעלה", "ומר", "סבר", "לא", "אמרינן", "היכר", "של", "מטה", "כהיכר", "של", "מעלה"]
def paragraph4 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "אמרינן", "היכר", "של", "מטה", "כהיכר", "של", "מעלה", "והכא", "בגזירה", "שמא", "יפחות", "קמיפלגי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev enough (marker equivalent erosionConcern : Bool) := marker && equivalent && !erosionConcern

theorem textualCase  :
    ((words.drop 8).take 7 = ["דכולי", "עלמא", "קסברי", "מותר", "להשתמש", "תחת", "הקורה"] ∧
     (words.drop 18).take 10 = ["מר", "סבר", "קורה", "משום", "היכר", "ומר", "סבר", "קורה", "משום", "מחיצה"]) ∧
    (enough true true false ≠ enough false true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 35).take 9 = ["והכא", "בהיכר", "של", "מטה", "ובהיכר", "של", "מעלה", "קא", "מיפלגי"] ∧
     (words.drop 74).take 5 = ["והכא", "בגזירה", "שמא", "יפחות", "קמיפלגי:"]) ∧
    (enough true false e = enough true true true ∧ enough true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeExplanationsForTheLowerMarker
