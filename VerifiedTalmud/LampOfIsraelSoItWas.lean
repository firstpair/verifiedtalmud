import VerifiedTalmud.Catalog
/-! 10a:1. Three against three. So it was. -/
namespace Talmud.LampOfIsraelSoItWas
open Catalog

def words : List String := ["ועיבור", "שנה", "ל'", "אישתקד", "עשינו", "שניהם", "מלאין", "דל", "תלתא", "לבהדי", "תלתא", "וקם", "ליה", "בדוכתיה", "אמר", "ליה", "נר", "ישראל", "כן", "הוה:"]

abbrev net3235 (removed added : Nat) : Int := (added : Int) - removed

theorem textualCase  :
    ((words.drop 7).take 7 = ["דל", "תלתא", "לבהדי", "תלתא", "וקם", "ליה", "בדוכתיה"]) ∧
    (net3235 3 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["אמר", "ליה", "נר", "ישראל", "כן", "הוה:"]) ∧
    (net3235 3 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LampOfIsraelSoItWas
