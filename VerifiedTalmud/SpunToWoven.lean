import VerifiedTalmud.Catalog
/-! 26b:6. Designation counts there. Like spun for woven. -/
namespace Talmud.SpunToWoven
open Catalog

def words : List String := ["ואפילו", "למאן", "דאמר", "הזמנה", "מילתא", "היא", "ה\"מ", "כגון", "האורג", "בגד", "למת", "אבל", "הכא", "כטווי", "לאריג", "דמי", "וליכא", "למאן", "דאמר"]

abbrev designation3844 : Bool := false

theorem textualCase  :
    ((words.drop 6).take 5 = ["ה\"מ", "כגון", "האורג", "בגד", "למת"]) ∧
    (designation3844 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["אבל", "הכא", "כטווי", "לאריג", "דמי"]) ∧
    (designation3844 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpunToWoven
