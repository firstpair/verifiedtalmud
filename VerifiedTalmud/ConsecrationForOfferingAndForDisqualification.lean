import VerifiedTalmud.Catalog
/-! 100a:14–15. For an otherwise eligible daytime offering, the first coordinate is consecration for offering and the second is exposure to disqualification. The answer allows the disqualification effect even when the service vessel receives the item at the wrong time. -/
namespace Talmud.ConsecrationForOfferingAndForDisqualification
open Catalog

def paragraph14 : List String := ["מיתיבי", "כל", "הקרב", "ביום", "קדוש", "ביום", "בלילה", "קדוש", "בלילה", "בין", "ביום", "ובין", "בלילה", "קדוש", "בין", "ביום", "ובין", "בלילה"]
def paragraph15 : List String := ["כל", "הקרב", "ביום", "קדוש", "ביום", "ביום", "אין", "בלילה", "לא", "אינו", "קדוש", "ליקרב", "אבל", "קדוש", "ליפסל"]

def words : List String := paragraph14 ++ paragraph15
abbrev effects (properTime : Bool) := (properTime,true)

theorem textualCase  :
    ((words.drop 1).take 5 = ["כל", "הקרב", "ביום", "קדוש", "ביום"] ∧
     (words.drop 23).take 4 = ["ביום", "אין", "בלילה", "לא"]) ∧
    ((effects true).1 = true ∧ (effects false).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 6 = ["אינו", "קדוש", "ליקרב", "אבל", "קדוש", "ליפסל"]) ∧
    ((effects p).1 ≠ (effects p).2 ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ConsecrationForOfferingAndForDisqualification
