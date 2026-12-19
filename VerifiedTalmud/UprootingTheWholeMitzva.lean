import VerifiedTalmud.Catalog
/-! 4a:6–7. The flag says whether the whole mitzva is uprooted. Liable. -/
namespace Talmud.UprootingTheWholeMitzva
open Catalog

def paragraph6 : List String := ["הורו", "לו", "ב\"ד", "לעקור", "את", "כל", "הגוף:", "ת\"ר", "(ויקרא", "ד,", "יג)", "ונעלם", "דבר", "ולא", "שיעקר", "המצוה", "כולה", "כיצד", "אמרו", "אין", "נדה", "בתורה", "אין", "שבת", "בתורה", "אין", "עבודת", "כוכבים", "בתורה", "יכול", "יהו", "חייבין", "ת\"ל", "ונעלם", "דבר", "ולא", "שתתעלם", "מצוה", "כולה", "הרי", "אלו", "פטורין"]
def paragraph7 : List String := ["אבל", "אמרו", "יש", "נדה", "בתורה", "אבל", "הבא", "על", "שומרת", "יום", "כנגד", "יום", "פטור", "יש", "שבת", "בתורה", "אבל", "המוציא", "מרשות", "היחיד", "לרשות", "הרבים", "פטור", "יש", "עבודת", "כוכבים", "בתורה", "אבל", "המשתחוה", "פטור", "יכול", "יהו", "פטורין", "תלמוד", "לומר", "ונעלם", "דבר", "ולא", "כל", "הגוף"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable3682 (whole : Bool) : Bool := !whole

theorem textualCase  :
    ((words.drop 17).take 8 = ["כיצד", "אמרו", "אין", "נדה", "בתורה", "אין", "שבת", "בתורה"]) ∧
    (liable3682 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 72).take 10 = ["יכול", "יהו", "פטורין", "תלמוד", "לומר", "ונעלם", "דבר", "ולא", "כל", "הגוף"]) ∧
    (liable3682 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootingTheWholeMitzva
