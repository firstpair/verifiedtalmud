import VerifiedTalmud.Catalog
/-! 88a:18–19. A convert has no legal lineage above him but has it below; a slave has neither. The verse on fathers and sons excludes only one with no lineage in either direction. -/
namespace Talmud.LineageAndTestimony
open Catalog

def paragraph18 : List String := ["ועבד", "נפקא", "ליה", "בקל", "וחומר", "מגר", "ומה", "גר", "דלמעלה", "הוא", "דאין", "לו", "חייס", "אבל", "למטה", "יש", "לו", "חייס", "פסול", "לעדות", "עבד", "שאין", "לו", "חייס", "לא", "למעלה", "ולא", "למטה", "אינו", "דין", "שיהא", "פסול", "לעדות"]
def paragraph19 : List String := ["אלא", "מדכתב", "רחמנא", "לא", "יומתו", "אבות", "על", "בנים", "דמשמע", "לא", "יומתו", "על", "פי", "אבות", "שאין", "לו", "חייס", "בנים", "שמע", "מינה", "עבד", "שאין", "לו", "חייס", "לא", "למעלה", "ולא", "למטה", "הוא", "דפסול", "לעדות", "אבל", "גר", "כיון", "דיש", "לו", "חייס", "למטה", "כשר", "לעדות"]

def words : List String := paragraph18 ++ paragraph19
abbrev fit (lineageAbove lineageBelow : Bool) := lineageAbove || lineageBelow

theorem textualCase (b : Bool) :
    ((words.drop 20).take 13 = ["עבד", "שאין", "לו", "חייס", "לא", "למעלה", "ולא", "למטה", "אינו", "דין", "שיהא", "פסול", "לעדות"]) ∧
    (fit false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 65).take 8 = ["גר", "כיון", "דיש", "לו", "חייס", "למטה", "כשר", "לעדות"]) ∧
    (fit false true = true ∧ fit false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LineageAndTestimony
