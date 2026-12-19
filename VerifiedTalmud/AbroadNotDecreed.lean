import VerifiedTalmud.Catalog
/-! 21a:11. Sell. Distant. -/
namespace Talmud.AbroadNotDecreed
open Catalog

def words : List String := ["ובחו\"ל", "מוכרין", "וכו':", "מאי", "טעמא", "כיון", "דמרחק", "לא", "גזרינן"]

abbrev decreed5593 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ובחו\"ל", "מוכרין"]) ∧
    (decreed5593 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["כיון", "דמרחק", "לא", "גזרינן"]) ∧
    (decreed5593 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbroadNotDecreed
