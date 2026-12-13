import VerifiedTalmud.Catalog
/-! 131a:11. For the daughters’ maintenance clause consider express writing and the binding court condition as alternative grounds. Hold the status of the condition variable and ask when both possible values give the same obligation. -/
namespace Talmud.AbayeCourtCondition
open Catalog

def words : List String := ["הדר", "אמר", "אביי", "לאו", "מילתא", "היא", "דאמרי", "דתנן", "לא", "כתב", "לה", "בנן", "נוקבן", "דיהויין", "ליכי", "מינאי", "יהויין", "יתבן", "בביתי", "ויתזנן", "מנכסאי", "עד", "דתילקחן", "לגוברין", "חייב", "שהוא", "תנאי", "ב\"ד"]

abbrev bound (written court : Bool) := written = true ∨ court = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["הדר", "אמר", "אביי"] ∧
     (words.drop 8).take 3 = ["לא", "כתב", "לה"] ∧
     (words.drop 24).take 4 = ["חייב", "שהוא", "תנאי", "ב\"ד"]) ∧
    ((bound w c ∧ w = false) ↔ c = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 2 = ["ויתזנן", "מנכסאי"] ∧
     (words.drop 24).take 4 = ["חייב", "שהוא", "תנאי", "ב\"ד"]) ∧
    ((bound w false ↔ bound w true) ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AbayeCourtCondition
