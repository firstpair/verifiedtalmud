import VerifiedTalmud.Catalog
/-! 10a:1–6. Within sanctuary impurity, awareness at both ends calls for an individual offering. Initial awareness alone gives suspension through the inner goat and final awareness alone gives atonement through the outer goat with Yom Kippur. The argument excludes the designated New Moon and annual functions. Neither initial nor final awareness remains. -/
namespace Talmud.WhichAwarenessPatternRemains
open Catalog

def paragraph1 : List String := ["ואיתקוש", "שעירי", "הרגלים", "לשעירי", "ראשי", "חדשים", "מה", "שעיר", "דראש", "חודש", "במילתא", "דקודש", "מכפרי", "אף", "שעירי", "רגלים", "במילתא", "דקודש", "מכפרי"]
def paragraph2 : List String := ["וכי", "תימא", "ניכפרו", "אדראש", "חדש", "הא", "אמרינן", "אותה", "אותה", "נושא", "עון", "ואין", "אחר", "נושא", "עון"]
def paragraph3 : List String := ["וכי", "תימא", "ניכפרו", "אדיום", "הכפורים", "הא", "אמרי'", "(ויקרא", "טז,", "לד)", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה"]
def paragraph4 : List String := ["אמאי", "מכפרי"]
def paragraph5 : List String := ["אי", "על", "שיש", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "האי", "בר", "קרבן", "הוא", "אי", "על", "שיש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "האי", "שעיר", "הנעשה", "בפנים", "ויום", "הכפורים", "תולה", "אי", "על", "שאין", "בה", "ידיעה", "בתחלה", "אבל", "יש", "בה", "ידיעה", "בסוף", "האי", "שעיר", "הנעשה", "בחוץ", "ויום", "הכפורים", "מכפר"]
def paragraph6 : List String := ["על", "כרחך", "אינו", "מכפר", "אלא", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev route258 (before after : Bool) := if before then (if after then "individual" else "inner") else if after then "outer" else "festival"

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואיתקוש", "שעירי", "הרגלים", "לשעירי", "ראשי", "חדשים"] ∧
     (words.drop 44).take 2 = ["אחת", "בשנה"] ∧
     (words.drop 65).take 4 = ["האי", "בר", "קרבן", "הוא"] ∧
     (words.drop 79).take 7 = ["האי", "שעיר", "הנעשה", "בפנים", "ויום", "הכפורים", "תולה"] ∧
     (words.drop 97).take 7 = ["האי", "שעיר", "הנעשה", "בחוץ", "ויום", "הכפורים", "מכפר"]) ∧
    (route258 true true = "individual" ∧ route258 true false = "inner" ∧ route258 false true = "outer") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 104).take 13 = ["על", "כרחך", "אינו", "מכפר", "אלא", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף:"]) ∧
    (route258 a b = "festival" ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhichAwarenessPatternRemains
