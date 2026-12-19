import VerifiedTalmud.Catalog
/-! 49b:3. Exists. Pleased husband. -/
namespace Talmud.PleasedMyHusband
open Catalog

def words : List String := ["הא", "ראיה", "יש", "תימא", "נחת", "רוח", "עשיתי", "לבעלי"]

abbrev pleased5398 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "ראיה", "יש"]) ∧
    (pleased5398 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["תימא", "נחת", "רוח", "עשיתי", "לבעלי"]) ∧
    (pleased5398 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PleasedMyHusband
