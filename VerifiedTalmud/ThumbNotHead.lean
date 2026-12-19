import VerifiedTalmud.Catalog
/-! 6b:4. Atoned. Not. -/
namespace Talmud.ThumbNotHead
open Catalog

def words : List String := ["התם", "נמי", "כיפר", "מתן", "בהונות", "לא", "כיפר", "מתנות", "הראש"]

abbrev atonedHead5186 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 3 = ["כיפר", "מתן", "בהונות"]) ∧
    (atonedHead5186 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["לא", "כיפר", "מתנות", "הראש"]) ∧
    (atonedHead5186 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThumbNotHead
