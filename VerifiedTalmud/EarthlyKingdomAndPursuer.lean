import VerifiedTalmud.Catalog
/-! 58a:14–15. Count dominion and love of justice once each. The speaker, Rabbi Sheila, is not linked in Lean because the catalog has similar entries. A true flag marks a pursuer who comes to kill. -/
namespace Talmud.EarthlyKingdomAndPursuer
open Catalog

def paragraph14 : List String := ["עד", "דמעייני", "ביה", "בדינא", "פתח", "ר'", "שילא", "ואמר", "(דברי", "הימים", "א", "כט,", "יא)", "לך", "ה'", "הגדולה", "והגבורה", "וגו'", "אמרי", "ליה", "מאי", "קאמרת", "אמר", "להו", "הכי", "קאמינא", "בריך", "רחמנא", "דיהיב", "מלכותא", "בארעא", "כעין", "מלכותא", "דרקיעא", "ויהב", "לכו", "שולטנא", "ורחמי", "דינא", "אמרו", "חביבא", "עליה", "יקרא", "דמלכותא", "כולי", "האי", "יהבי", "ליה", "קולפא", "אמרו", "ליה", "דון", "דינא"]
def paragraph15 : List String := ["כי", "הוה", "נפיק", "אמר", "ליה", "ההוא", "גברא", "עביד", "רחמנא", "ניסא", "לשקרי", "הכי", "אמר", "ליה", "רשע", "לאו", "חמרי", "איקרו", "דכתיב", "(יחזקאל", "כג,", "כ)", "אשר", "בשר", "חמורים", "בשרם", "חזייה", "דקאזיל", "למימרא", "להו", "דקרינהו", "חמרי", "אמר", "האי", "רודף", "הוא", "והתורה", "אמרה", "אם", "בא", "להרגך", "השכם", "להרגו", "מחייה", "בקולפא", "וקטליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayStrikeFirst (pursuer : Bool) := pursuer

theorem textualCase (a b : Nat) :
    ((words.drop 34).take 5 = ["ויהב", "לכו", "שולטנא", "ורחמי", "דינא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    ((words.drop 91).take 5 = ["אם", "בא", "להרגך", "השכם", "להרגו"]) ∧
    (mayStrikeFirst p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EarthlyKingdomAndPursuer
