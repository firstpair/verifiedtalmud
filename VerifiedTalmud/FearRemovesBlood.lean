import VerifiedTalmud.Catalog
/-! 9a:7. The flag says whether there is fear. No examination. -/
namespace Talmud.FearRemovesBlood
open Catalog

def words : List String := ["אלמא", "וסתות", "דאורייתא", "וכיון", "דאיכא", "חרדה", "דמיה", "מסולקין", "ולא", "בעיא", "בדיקה", "הכא", "נמי", "דמיה", "מסולקין", "ולא", "בעיא", "בדיקה"]

abbrev examine3719 (fear : Bool) : Bool := !fear

theorem textualCase  :
    ((words.drop 3).take 5 = ["וכיון", "דאיכא", "חרדה", "דמיה", "מסולקין"]) ∧
    (examine3719 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["הכא", "נמי", "דמיה", "מסולקין", "ולא", "בעיא", "בדיקה"]) ∧
    (examine3719 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FearRemovesBlood
