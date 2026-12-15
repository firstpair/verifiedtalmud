import VerifiedTalmud.Catalog
/-! 69a:5. Fix mixed fabric and compare covering with spreading beneath before applying the safeguard. Apply the rabbinic restriction to the proposed use beneath the sleeper. -/
namespace Talmud.MixedFabricBeneathTheSleeper
open Catalog

def words : List String := ["וכי", "תימא", "כלאים", "בלבישה", "והעלאה", "הוא", "דאסור", "בהצעה", "שרי", "והתניא", "(ויקרא", "יט,", "יט)", "לא", "יעלה", "עליך", "אבל", "אתה", "מותר", "להציעו", "תחתיך", "אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תיכרך", "נימא", "אחת", "על", "בשרו"]

abbrev prohibited (above safeguard : Bool) := above || safeguard

theorem textualCase (a : Bool) :
    ((words.drop 13).take 8 = ["לא", "יעלה", "עליך", "אבל", "אתה", "מותר", "להציעו", "תחתיך"]) ∧
    (prohibited a false = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 12 = ["אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תיכרך", "נימא", "אחת", "על", "בשרו"]) ∧
    (prohibited a true ≠ prohibited a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MixedFabricBeneathTheSleeper
