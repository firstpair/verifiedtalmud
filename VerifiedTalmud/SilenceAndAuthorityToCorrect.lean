import VerifiedTalmud.Catalog
/-! 88a:1–2, 88a:5–6, 88a:7, 88a:8–9. An admission and absence of an established prohibition each supply a local explanation. Neither is present in the target case merely from having one witness. Allow a stranger to contribute from his own produce. Without actual permission he has control exactly when consent is not required. Separate monetary sanctity, amenable to redemption, from bodily sanctity where the person who consecrated can seek release. Both supply possible control. On the nonredeemable account of a konam, an outsider reporting another’s successful petition personally controls neither route. The report’s credibility still needs proof. -/
namespace Talmud.SilenceAndAuthorityToCorrect
open Catalog

def paragraph1 : List String := ["מ\"ט", "קא", "מחייבי", "רבנן", "אילימא", "משום", "דמהימן", "והא", "תרי", "בעלמא", "דאע\"ג", "דקא", "מכחיש", "להו", "אינהו", "מהימני", "וקא", "פטרי", "רבנן", "אלא", "לאו", "משום", "דאישתיק", "ושתיקה", "כהודאה", "דמיא"]
def paragraph2 : List String := ["אלא", "סברא", "היא", "מידי", "דהוה", "אחתיכה", "ספק", "של", "חלב", "ספק", "של", "שומן", "ואתא", "עד", "אחד", "ואמר", "ברי", "לי", "דשומן", "הוא", "דמהימן"]
def paragraph5 : List String := ["האי", "טבל", "היכי", "דמי", "אי", "דידיה", "משום", "דבידו", "לתקנו", "אלא", "דאחר", "מאי", "קסבר"]
def paragraph6 : List String := ["אי", "קא", "סבר", "תורם", "משלו", "על", "של", "חברו", "אינו", "צריך", "דעת", "בעלים", "משום", "דבידו", "לתקנו", "ואי", "קסבר", "צריך", "דעת", "בעלים", "ואמר", "אנא", "ידענא", "ביה", "דמתקן", "היא", "גופה", "מנלן"]
def paragraph7 : List String := ["הקדש", "נמי", "אי", "קדושת", "דמים", "משום", "דבידו", "לפדותו", "אי", "קדושת", "הגוף", "אי", "דידיה", "משום", "דבידו", "לאיתשולי", "עליה", "אלא", "דאחר", "ואמר", "ידענא", "ביה", "דאיתשיל", "מריה", "עליה", "היא", "גופה", "מנלן"]
def paragraph8 : List String := ["קונמות", "נמי", "אי", "קסבר", "יש", "מעילה", "בקונמות", "וקדושת", "דמים", "נחתא", "להו", "משום", "דבידו", "לפדותו", "ואי", "קסבר", "אין", "מעילה", "בקונמות", "ואיסור", "בעלמא", "הוא", "דרכיב", "להו", "אכתפיה", "אי", "דידיה", "משום", "דבידו", "לאיתשולי", "עליה"]
def paragraph9 : List String := ["אלא", "דאחר", "ואמר", "אנא", "ידענא", "דאיתשיל", "מריה", "עליה", "היא", "גופה", "מנלן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context87bp22 : List String := ["אמרו", "לו", "מה", "אם", "ירצה", "לומר", "מזיד", "הייתי", "רישא"]
def context88ap3 : List String := ["מי", "דמי", "התם", "לא", "איתחזק", "איסורא", "הכא", "איתחזק", "איסורא", "דאשת", "איש", "ואין", "דבר", "שבערוה", "פחות", "משנים"]
def explained (admission noPresumption : Bool) := admission || noPresumption
def control (owner consentNeeded : Bool) := owner || !consentNeeded
def canFix (redeemable mayAsk : Bool) := redeemable || mayAsk

theorem differentGrounds  :
    ((words.drop 23).take 3 = ["ושתיקה", "כהודאה", "דמיא"] ∧
     (words.drop 32).take 6 = ["ספק", "של", "חלב", "ספק", "של", "שומן"]) ∧
    (((context87bp22.drop 0).take 8 = ["אמרו", "לו", "מה", "אם", "ירצה", "לומר", "מזיד", "הייתי"] ∧ (context88ap3.drop 2).take 4 = ["התם", "לא", "איתחזק", "איסורא"]) ∧ (explained true false = true ∧ explained false true = true ∧ explained false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem tithing (need : Bool) :
    ((words.drop 51).take 5 = ["אי", "דידיה", "משום", "דבידו", "לתקנו"] ∧
     (words.drop 69).take 3 = ["צריך", "דעת", "בעלים"]) ∧
    (control false need = !need) := by
  refine ⟨by decide, ?_⟩
  cases need <;> decide

theorem consecration  :
    ((words.drop 90).take 6 = ["אי", "קדושת", "דמים", "משום", "דבידו", "לפדותו"]) ∧
    (canFix true false = canFix false true ∧ canFix true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem anotherVow  :
    ((words.drop 116).take 2 = ["קונמות", "נמי"] ∧
     (words.drop 152).take 3 = ["דאיתשיל", "מריה", "עליה"]) ∧
    (canFix false false = false ∧ canFix false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilenceAndAuthorityToCorrect
