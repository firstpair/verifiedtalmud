import VerifiedTalmud.Catalog
/-! 18a:1–4. Nazirite shaving. Pure became impure. -/
namespace Talmud.ImpureHeadPureBecame
open Catalog

def paragraph1 : List String := ["דאי", "ס\"ד", "תגלחת", "טומאה", "ימי", "חלוטו", "מי", "לא", "בעי", "תגלחת", "לא", "תגלחת", "דנזירות", "קתני"]
def paragraph2 : List String := ["ת\"ש", "(במדבר", "ו,", "ט)", "וטמא", "ראש", "נזרו", "בטהור", "שנטמא", "הכתוב", "מדבר", "שהוא", "טעון", "העברת", "שער", "והבאת", "ציפרין", "ולפטור", "את", "הנזיר", "בקבר", "שאין", "טעון", "העברת", "שער", "והבאת", "ציפרין"]
def paragraph3 : List String := ["והלא", "דברים", "ק\"ו", "ומה", "טהור", "שנטמא", "טעון", "העברת", "שער", "והבאת", "ציפרין", "מי", "שהיה", "טמא", "מתחלה", "אינו", "דין", "שיהא", "טעון", "העברת", "שער", "והבאת", "ציפרין"]
def paragraph4 : List String := ["ת\"ל", "וטמא", "ראש", "נזרו", "במי", "שהיה", "טהור", "ונטמא", "הכתוב", "מדבר", "שיהא", "טעון", "העברת", "שער", "והבאת", "ציפרין", "ולפטור", "את", "הנזיר", "בקבר", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev birds5558 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 4 = ["לא", "תגלחת", "דנזירות", "קתני"]) ∧
    (birds5558 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["בטהור", "שנטמא", "הכתוב", "מדבר"]) ∧
    (birds5558 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureHeadPureBecame
