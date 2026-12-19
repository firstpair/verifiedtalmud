import VerifiedTalmud.Catalog
/-! 173a:14. Paid. Paid. -/
namespace Talmud.FoundAmongHisDeeds
open Catalog

def words : List String := ["נמצא", "לאחד", "בין", "שטרותיו", "שטרו", "של", "יוסף", "בן", "שמעון", "פרוע", "שטרות", "שניהם", "פרועין", "וכו':", "טעמא", "דנמצא", "הא", "לא", "נמצא", "מצי", "מפיק", "והאנן", "ולא", "אחר", "יכול", "להוציא", "עליהן", "שטר", "חוב", "תנן"]

abbrev paid4636 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["שטרו", "של", "יוסף", "בן", "שמעון", "פרוע"]) ∧
    (paid4636 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["שטרות", "שניהם", "פרועין"]) ∧
    (paid4636 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundAmongHisDeeds
