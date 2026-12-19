import VerifiedTalmud.Catalog
/-! 29a:11. All. Yes. -/
namespace Talmud.AllObligatedShofar
open Catalog

def words : List String := ["אמר", "מר", "הכל", "חייבין", "בתקיעת", "שופר", "כהנים", "לוים", "וישראלים", "פשיטא", "אי", "הני", "לא", "מיחייבי", "מאן", "מיחייבי"]

abbrev obvious5693 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["הכל", "חייבין", "בתקיעת", "שופר"]) ∧
    (obvious5693 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אי", "הני", "לא", "מיחייבי", "מאן", "מיחייבי"]) ∧
    (obvious5693 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllObligatedShofar
