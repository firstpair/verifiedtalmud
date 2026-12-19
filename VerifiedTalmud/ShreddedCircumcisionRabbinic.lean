import VerifiedTalmud.Catalog
/-! 72a:8–9. Included. Rabbinic; verse a support. -/
namespace Talmud.ShreddedCircumcisionRabbinic
open Catalog

def paragraph8 : List String := ["מאי", "ואומר", "וכי", "תימא", "האי", "המול", "ימול", "לרבות", "ציצין", "המעכבים", "את", "המילה", "ת\"ש", "את", "בריתי", "הפר", "לרבות", "את", "המשוך"]
def paragraph9 : List String := ["הוא", "סבר", "מדקא", "נסיב", "לה", "הש\"ס", "קרא", "דאורייתא", "היא", "ולא", "היא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def words : List String := paragraph8 ++ paragraph9
abbrev rabbinic4607 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 6 = ["את", "בריתי", "הפר", "לרבות", "את", "המשוך"]) ∧
    (rabbinic4607 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["ולא", "היא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (rabbinic4607 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShreddedCircumcisionRabbinic
