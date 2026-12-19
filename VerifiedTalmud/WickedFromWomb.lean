import VerifiedTalmud.Catalog
/-! 83a:1. Wicked from womb. Shabtai hoarder. -/
namespace Talmud.WickedFromWomb
open Catalog

def words : List String := ["(תהלים", "נח,", "ד)", "זורו", "רשעים", "מרחם", "נפק", "מינה", "שבתאי", "אצר", "פירי"]

abbrev estranged5236 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["זורו", "רשעים", "מרחם"]) ∧
    (estranged5236 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["נפק", "מינה", "שבתאי", "אצר", "פירי"]) ∧
    (estranged5236 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedFromWomb
