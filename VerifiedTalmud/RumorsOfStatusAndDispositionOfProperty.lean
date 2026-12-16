import VerifiedTalmud.Catalog
/-! 89a:5–7. Each of the listed bare reports receives the same negative response, five in the first list and two in the second. Consecration and abandonment share one plural dismissal. Neither report alone divests the owner. -/
namespace Talmud.RumorsOfStatusAndDispositionOfProperty
open Catalog

def paragraph5 : List String := ["ת\"ר", "בעולה", "אין", "חוששין", "לה", "נשואה", "אין", "חוששין", "לה", "ארוסה", "אין", "חוששין", "לה", "שלא", "לפלוני", "אין", "חוששין", "לה", "בעיר", "אחרת", "אין", "חוששין", "לה"]
def paragraph6 : List String := ["ממזרת", "אין", "חוששין", "לה", "שפחה", "אין", "חוששין", "לה"]
def paragraph7 : List String := ["הקדיש", "פלוני", "נכסיו", "הפקיר", "פלוני", "נכסיו", "אין", "חוששין", "להן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev dismiss141 (p : List String) := (p.filter (· == "חוששין")).length
abbrev acts141 := paragraph7.take 6

theorem textualCase  :
    ((words.drop 1).take 4 = ["בעולה", "אין", "חוששין", "לה"] ∧
     (words.drop 23).take 8 = ["ממזרת", "אין", "חוששין", "לה", "שפחה", "אין", "חוששין", "לה"]) ∧
    (dismiss141 paragraph5 = 5 ∧ dismiss141 paragraph6 = 2 ∧ dismiss141 (paragraph5 ++ paragraph6) = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 9 = ["הקדיש", "פלוני", "נכסיו", "הפקיר", "פלוני", "נכסיו", "אין", "חוששין", "להן"]) ∧
    (acts141.take 3 = ["הקדיש","פלוני","נכסיו"] ∧ acts141.drop 3 = ["הפקיר","פלוני","נכסיו"] ∧ paragraph7.drop 6 = ["אין","חוששין","להן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumorsOfStatusAndDispositionOfProperty
