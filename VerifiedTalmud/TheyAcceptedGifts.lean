import VerifiedTalmud.Catalog
/-! 110b:17. A gift. Accepted gifts. -/
namespace Talmud.TheyAcceptedGifts
open Catalog

def words : List String := ["וקא", "קרי", "מיהת", "מתנה", "ש\"מ", "מקבלי", "מתנות", "הוו", "ש\"מ:"]

abbrev gifts4688 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וקא", "קרי", "מיהת", "מתנה"]) ∧
    (gifts4688 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ש\"מ", "מקבלי", "מתנות", "הוו"]) ∧
    (gifts4688 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyAcceptedGifts
