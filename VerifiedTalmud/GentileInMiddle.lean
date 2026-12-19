import VerifiedTalmud.Catalog
/-! 96a:7. Sold. Unresolved. -/
namespace Talmud.GentileInMiddle
open Catalog

def words : List String := ["לא", "צריכא", "כגון", "דגזל", "ישראל", "וזבנה", "ניהליה", "והשביחה", "עובד", "כוכבים", "והדר", "עובד", "כוכבים", "וזבנה", "לישראל", "מאי", "מי", "אמרינן", "כיון", "דמעיקרא", "ישראל", "והדר", "ישראל", "עבדי", "רבנן", "תקנתא", "או", "דלמא", "כיון", "דאיכא", "עובד", "כוכבים", "באמצע", "לא", "עבדו", "ליה", "רבנן", "תקנתא", "תיקו:"]

abbrev resolved5410 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 5 = ["כגון", "דגזל", "ישראל", "וזבנה", "ניהליה"]) ∧
    (resolved5410 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["לא", "עבדו", "ליה", "רבנן", "תקנתא", "תיקו:"]) ∧
    (resolved5410 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileInMiddle
