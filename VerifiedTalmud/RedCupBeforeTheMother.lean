import VerifiedTalmud.Catalog
/-! 24a:12. They passed a red cup before the mother; without it nothing is known. The statement is Rav Kahana’s, left unnamed by convention. The first flag marks the red cup, the second the moment of mating. At the moment the male mounted her; at another time it does nothing. -/
namespace Talmud.RedCupBeforeTheMother
open Catalog

def words : List String := ["אמר", "מר", "ישראל", "היו", "משמרין", "אותה", "משעה", "שנוצרה", "מנא", "ידעינן", "אמר", "רב", "כהנא", "כוס", "אדום", "מעבירין", "לפניה", "בשעה", "שעולה", "עליה", "זכר"]

abbrev offspringRed (redCupPassed mating : Bool) : Bool := redCupPassed && mating

theorem textualCase (m : Bool) :
    ((words.drop 13).take 4 = ["כוס", "אדום", "מעבירין", "לפניה"]) ∧
    (offspringRed true true = true ∧ offspringRed false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 17).take 4 = ["בשעה", "שעולה", "עליה", "זכר"]) ∧
    (offspringRed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedCupBeforeTheMother
