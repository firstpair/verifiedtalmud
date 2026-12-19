import VerifiedTalmud.Catalog
/-! 67b:12. For an amulet. Red meat on coals and diluted wine. -/
namespace Talmud.RedMeatOnCoals
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "לקמיעא", "מאי", "אסותיה", "בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא"]

abbrev remedy3760 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["למאי", "נפקא", "מינה", "לקמיעא"]) ∧
    (remedy3760 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא"]) ∧
    (remedy3760 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedMeatOnCoals
