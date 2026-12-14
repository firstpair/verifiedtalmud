import VerifiedTalmud.Catalog
/-! 43a:4–5. The flags record that the colour faded in the first test and improved in the second. Rav Aḥai concludes that the two tests were taught as one procedure. It faded in the first test and improved in the second. -/
namespace Talmud.TwoTestsOfTekhelet
open Catalog

def paragraph4 : List String := ["מר", "ממשכי", "אייתי", "תכלתא", "בשני", "רב", "אחאי", "בדקוה", "בדרב", "יצחק", "בריה", "דרב", "יהודה", "ואיפרד", "חזותיה", "בדרב", "אדא", "ואישתנאי", "למעליותא"]
def paragraph5 : List String := ["סבר", "למיפסלה", "אמר", "להו", "רב", "אחאי", "אלא", "הא", "לא", "תכילתא", "היא", "ולא", "קלא", "אילן", "היא", "אלא", "שמע", "מינה", "שמועתא", "אהדדי", "איתמר"]

def words : List String := paragraph4 ++ paragraph5
abbrev fit (fadedInFirst improvedInSecond : Bool) := !fadedInFirst || improvedInSecond

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 5).take 2 = ["רב", "אחאי"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 9).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 13).take 2 = ["ואיפרד", "חזותיה"] ∧
     (words.drop 17).take 2 = ["ואישתנאי", "למעליותא"]) ∧
    (fit f s = false ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 35).take 5 = ["שמע", "מינה", "שמועתא", "אהדדי", "איתמר"]) ∧
    (fit true true = true ∧ (fit false s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoTestsOfTekhelet
