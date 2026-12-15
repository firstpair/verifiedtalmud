import VerifiedTalmud.Catalog
/-! 46b:15–17. Under the two hypotheses only personal atonement is treated as waivable. Leave the dilemma open. Allow need for atonement even among the righteous as in the cited answer. Both explanations then remain compatible. -/
namespace Talmud.BurialAndTheLimitsOfWaiver
open Catalog

def paragraph15 : List String := ["איבעיא", "להו", "קבורה", "משום", "בזיונא", "הוא", "או", "משום", "כפרה", "הוא"]
def paragraph16 : List String := ["למאי", "נפקא", "מינה", "דאמר", "לא", "בעינא", "דליקברוה", "לההוא", "גברא", "אי", "אמרת", "משום", "בזיונא", "הוא", "לא", "כל", "כמיניה", "ואי", "אמרת", "משום", "כפרה", "הוא", "הא", "אמר", "לא", "בעינא", "כפרה", "מאי"]
def paragraph17 : List String := ["ת\"ש", "מדאיקבור", "צדיקי", "ואי", "אמרת", "משום", "כפרה", "צדיקי", "לכפרה", "צריכי", "אין", "דכתיב", "(קהלת", "ז,", "כ)", "אדם", "אין", "צדיק", "בארץ", "אשר", "יעשה", "טוב", "ולא", "יחטא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev required (atonement declines : Bool) := !(atonement && declines)
abbrev consistent (atonement needs : Bool) := !atonement || needs

theorem textualCase (d : Bool) :
    ((words.drop 2).take 8 = ["קבורה", "משום", "בזיונא", "הוא", "או", "משום", "כפרה", "הוא"] ∧
     (words.drop 19).take 8 = ["אי", "אמרת", "משום", "בזיונא", "הוא", "לא", "כל", "כמיניה"]) ∧
    ((required true d ≠ required false d) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 39).take 2 = ["מדאיקבור", "צדיקי"] ∧
     (words.drop 53).take 9 = ["אדם", "אין", "צדיק", "בארץ", "אשר", "יעשה", "טוב", "ולא", "יחטא"]) ∧
    (consistent true true = true ∧ consistent false true = true ∧ consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurialAndTheLimitsOfWaiver
