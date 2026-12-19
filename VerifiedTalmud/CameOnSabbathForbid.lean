import VerifiedTalmud.Catalog
/-! 66b:1. Asked. No renouncing. -/
namespace Talmud.CameOnSabbathForbid
open Catalog

def words : List String := ["אלא", "לאו", "דאתא", "בשבתא", "וקתני", "אוסרין", "ואין", "מערבין", "אין", "מבטלין", "שמע", "מינה"]

abbrev renounce5353 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "לאו", "דאתא", "בשבתא"]) ∧
    (renounce5353 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["וקתני", "אוסרין", "ואין", "מערבין", "אין", "מבטלין"]) ∧
    (renounce5353 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CameOnSabbathForbid
