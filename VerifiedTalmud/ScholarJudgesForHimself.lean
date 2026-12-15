import VerifiedTalmud.Catalog
/-! 17a:3. The first flag marks a Torah scholar, the second a matter that is certain to him. Rav Yosef says a scholar may enforce judgment for himself. The flags are as above. Only in a matter that is decided and certain to him. -/
namespace Talmud.ScholarJudgesForHimself
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "צורבא", "מרבנן", "עביד", "דינא", "לנפשיה", "במילתא", "דפסיקא", "ליה"]

abbrev selfJudgment (scholar certain : Bool) : Bool := scholar && certain

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "צורבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 5 = ["צורבא", "מרבנן", "עביד", "דינא", "לנפשיה"]) ∧
    (selfJudgment true true = true ∧ selfJudgment false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 3 = ["במילתא", "דפסיקא", "ליה"]) ∧
    (selfJudgment true false = false ∧ selfJudgment s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScholarJudgesForHimself
