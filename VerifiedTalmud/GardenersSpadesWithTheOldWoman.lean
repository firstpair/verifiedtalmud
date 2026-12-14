import VerifiedTalmud.Catalog
/-! 36a:11–14. The first flag marks that the owners themselves deposited the spades with her every day, the second a general rule exempting a bailee who hands over to another bailee. Rav Ḥisda says Rav stated no such rule. The flags mark that the cow died and that it died naturally. -/
namespace Talmud.GardenersSpadesWithTheOldWoman
open Catalog

def paragraph11 : List String := ["אמר", "רב", "חסדא", "הא", "דרב", "לאו", "בפירוש", "אתמר", "אלא", "מכללא", "דהנהו", "גינאי", "דכל", "יומא", "הוו", "מפקדי", "מרייהו", "גבה", "דההיא", "סבתא", "יומא", "חד", "אפקדינהו", "לגבי", "חד", "מינייהו", "שמע", "קלא", "בי", "הלולא", "נפק", "אזל", "אפקדינהו", "לגבה", "דההיא", "סבתא", "אדאזל", "ואתא", "אגנוב", "מרייהו"]
def paragraph12 : List String := ["אתא", "לקמיה", "דרב", "ופטריה", "מאן", "דחזא", "סבר", "משום", "שומר", "שמסר", "לשומר", "פטור", "ולא", "היא", "שאני", "התם", "דכל", "יומא", "נמי", "אינהו", "גופייהו", "גבה", "דההיא", "סבתא", "הוו", "מפקדי", "להו"]
def paragraph13 : List String := ["יתיב", "ר'", "אמי", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "ר'", "אבא", "בר", "ממל", "לר'", "אמי", "השוכר", "פרה", "מחבירו", "והשאילה", "לאחר", "ומתה", "כדרכה", "ישבע", "השוכר", "שמתה", "כדרכה", "והשואל", "משלם", "לשוכר", "ואם", "איתא", "לימא", "ליה", "אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר", "א\"ל", "הכא", "במאי", "עסקינן", "בשנתנו", "לו", "(רשות", "הבעלים)", "להשאיל"]
def paragraph14 : List String := ["אי", "הכי", "לבעלים", "בעי", "לשלומי", "דאמרו", "ליה", "לדעתך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev exemptTransfer (ownersOwnPractice generalRule : Bool) := ownersOwnPractice || generalRule
abbrev borrowerPaysRenter (died naturally : Bool) := died && naturally

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav» then decide ((words.drop 41).take 2 = ["לקמיה", "דרב"]) else
  if p = «rabbi-ammi» then decide ((words.drop 69).take 2 = ["אמי", "וקאמר"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 76).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 54).take 7 = ["שאני", "התם", "דכל", "יומא", "נמי", "אינהו", "גופייהו"]) ∧
    (exemptTransfer true false = true ∧ exemptTransfer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 86).take 4 = ["ומתה", "כדרכה", "ישבע", "השוכר"]) ∧
    (borrowerPaysRenter d n = true ↔ (d = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.GardenersSpadesWithTheOldWoman
