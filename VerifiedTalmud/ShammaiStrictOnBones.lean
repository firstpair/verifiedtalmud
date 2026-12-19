import VerifiedTalmud.Catalog
/-! 52b:9. Stringent. Spine and skull. -/
namespace Talmud.ShammaiStrictOnBones
open Catalog

def words : List String := ["שאני", "שמאי", "דמחמיר", "ליפשוט", "מינה", "טעמא", "דבית", "שמאי", "דמחמיר", "הא", "רבנן", "עד", "דאיכא", "שדרה", "וגולגולת", "לא", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דשמאי", "אלא", "בעצם", "אחד", "דאתי", "מן", "השדרה", "ומן", "הגולגולת", "אבל", "היכא", "דאיתיה", "בעיניה", "אפילו", "חדא", "מינהון"]

abbrev strict4950 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["שאני", "שמאי", "דמחמיר"]) ∧
    (strict4950 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["עד", "דאיכא", "שדרה", "וגולגולת"]) ∧
    (strict4950 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiStrictOnBones
