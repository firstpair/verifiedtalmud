import VerifiedTalmud.Catalog
/-! 57a:3. Might think stringency only. Both cases needed. -/
namespace Talmud.BothJubileeAndTitheNeeded
open Catalog

def words : List String := ["ואי", "אשמעינן", "שדה", "לחומרא", "אי", "נמי", "לכתחלה", "אבל", "הכא", "אימא", "לא", "צריכא"]

abbrev needBoth4437 (jubileeOnly : Bool) : Bool := jubileeOnly

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואי", "אשמעינן", "שדה", "לחומרא"]) ∧
    (needBoth4437 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אבל", "הכא", "אימא", "לא", "צריכא"]) ∧
    (needBoth4437 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothJubileeAndTitheNeeded
