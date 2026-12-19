import VerifiedTalmud.Catalog
/-! 13b:15. Asked. Parallel. -/
namespace Talmud.LevirateMarriedHillelDisqualify
open Catalog

def words : List String := ["נתייבמו", "בית", "הלל", "פוסלין", "כו':", "הא", "תו", "למה", "לי", "איידי", "דתנא", "חלצו", "תנא", "נמי", "נתייבמו"]

abbrev needed4975 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["הא", "תו", "למה", "לי"]) ∧
    (needed4975 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["איידי", "דתנא", "חלצו", "תנא", "נמי", "נתייבמו"]) ∧
    (needed4975 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateMarriedHillelDisqualify
