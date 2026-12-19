import VerifiedTalmud.Catalog
/-! 27b:2. Allowed by Torah. Forbidden. -/
namespace Talmud.WoolBeneathForbidden
open Catalog

def words : List String := ["וכי", "תימא", "כלאים", "בעליה", "ולבישה", "הוא", "דאסור", "אבל", "מימך", "תותיה", "שפיר", "דמי", "והתניא", "(ויקרא", "יט,", "יט)", "לא", "יעלה", "עליך", "אבל", "אתה", "מציעו", "תחתיך", "אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תיכרך", "נימא", "אחת", "על", "בשרו"]

abbrev beneath3736 : Bool := false

theorem textualCase  :
    ((words.drop 16).take 7 = ["לא", "יעלה", "עליך", "אבל", "אתה", "מציעו", "תחתיך"]) ∧
    (beneath3736 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן"]) ∧
    (beneath3736 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoolBeneathForbidden
