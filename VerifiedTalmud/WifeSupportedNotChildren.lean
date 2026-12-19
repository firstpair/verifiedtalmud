import VerifiedTalmud.Catalog
/-! 107a:10. The flag says whether the wife. Not. -/
namespace Talmud.WifeSupportedNotChildren
open Catalog

def words : List String := ["ת\"ש", "מי", "שהלך", "למדינת", "הים", "ואשתו", "תובעת", "מזונות", "ב\"ד", "יורדים", "לנכסיו", "וזנין", "ומפרנסין", "לאשתו", "אבל", "לא", "בניו", "ובנותיו", "ולא", "דבר", "אחר"]

abbrev supported5164 (wife : Bool) : Bool := wife

theorem textualCase  :
    ((words.drop 8).take 6 = ["ב\"ד", "יורדים", "לנכסיו", "וזנין", "ומפרנסין", "לאשתו"]) ∧
    (supported5164 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["אבל", "לא", "בניו", "ובנותיו"]) ∧
    (supported5164 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WifeSupportedNotChildren
