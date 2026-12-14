import VerifiedTalmud.Catalog
/-! 28a:12–13. If he adds any cut and completes it, yes; the Gemara asks whether this means a bird’s windpipe. The flag stands for the kind of offering; one sign suffices for a sin offering. One sign, gullet or windpipe, for the sin offering, two for the burnt offering. This refutes Rav Adda bar Ahava (gullet only), left unnamed since the catalog splits him; Rav Nahman appears only as an abbreviation. -/
namespace Talmud.OneSignForTheBirdSinOffering
open Catalog

def paragraph12 : List String := ["ת\"ש", "הרי", "שהיה", "חצי", "קנה", "פגום", "והוסיף", "עליו", "כל", "שהוא", "וגמרו", "שחיטתו", "כשרה", "מאי", "לאו", "בעוף", "ומאי", "גמרו", "גמרו", "לקנה", "לא", "בבהמה", "ומאי", "גמרו", "גמרו", "לוושט"]
def paragraph13 : List String := ["ת\"ש", "כיצד", "מולקין", "חטאת", "העוף", "חותך", "שדרה", "ומפרקת", "בלא", "רוב", "בשר", "עד", "שמגיע", "לוושט", "או", "לקנה", "הגיע", "לוושט", "או", "לקנה", "חותך", "סימן", "אחד", "ורוב", "בשר", "עמו", "ובעולה", "שנים", "או", "רוב", "שנים", "תיובתא", "דרב", "אדא", "בר", "אהבה", "תיובתא"]

def words : List String := paragraph12 ++ paragraph13
abbrev pinchValid (burntOffering : Bool) (signsCut : Nat) : Bool := if burntOffering then decide (2 ≤ signsCut) else decide (1 ≤ signsCut)

theorem textualCase (b : Bool) :
    ((words.drop 3).take 7 = ["חצי", "קנה", "פגום", "והוסיף", "עליו", "כל", "שהוא"]) ∧
    (pinchValid false 1 = true ∧ pinchValid b 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 46).take 11 = ["חותך", "סימן", "אחד", "ורוב", "בשר", "עמו", "ובעולה", "שנים", "או", "רוב", "שנים"]) ∧
    (pinchValid true 1 = false ∧ pinchValid false 1 = true ∧ pinchValid b 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OneSignForTheBirdSinOffering
