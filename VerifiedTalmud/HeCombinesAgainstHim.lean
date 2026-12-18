import VerifiedTalmud.Catalog
/-! 10a:1. The flag says whether the testimony is against his wife. No. -/
namespace Talmud.HeCombinesAgainstHim
open Catalog

def words : List String := ["פלוני", "בא", "על", "אשתי", "הוא", "ואחר", "מצטרפין", "להורגו", "אבל", "לא", "להורגה"]

abbrev valid2902 (againstWife : Bool) : Bool := !againstWife

theorem textualCase  :
    ((words.drop 0).take 8 = ["פלוני", "בא", "על", "אשתי", "הוא", "ואחר", "מצטרפין", "להורגו"]) ∧
    (valid2902 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["אבל", "לא", "להורגה"]) ∧
    (valid2902 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeCombinesAgainstHim
