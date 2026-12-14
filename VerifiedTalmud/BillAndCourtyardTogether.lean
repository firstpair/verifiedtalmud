import VerifiedTalmud.Catalog
/-! 77b:8–9. The first flag marks the rule that a husband acquires what his wife acquires. The second marks a bill and courtyard that come to her at once. Rava first distinguished a betrothed woman and then withdrew the distinction. -/
namespace Talmud.BillAndCourtyardTogether
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "עיליש", "לרבא", "מה", "שקנתה", "אשה", "קנה", "בעלה", "איכסיף"]
def paragraph9 : List String := ["לסוף", "איגלי", "מילתא", "דארוסה", "הואי", "אמר", "רבא", "אם", "אמרו", "בנשואה", "יאמרו", "בארוסה", "הדר", "אמר", "רבא", "לא", "שנא", "ארוסה", "ולא", "שנא", "נשואה", "גיטה", "וחצירה", "באין", "כאחד"]

def words : List String := paragraph8 ++ paragraph9
abbrev courtyardHers (husbandAcquires simultaneous : Bool) := !husbandAcquires || simultaneous

def inPassage (p : Person) : Bool :=
  if p = «rav-ilish» then decide ((words.drop 2).take 2 = ["רב", "עיליש"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ilish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["מה", "שקנתה", "אשה", "קנה", "בעלה"]) ∧
    (courtyardHers true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ilish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 10 = ["לא", "שנא", "ארוסה", "ולא", "שנא", "נשואה", "גיטה", "וחצירה", "באין", "כאחד"]) ∧
    (courtyardHers h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BillAndCourtyardTogether
