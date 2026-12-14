import VerifiedTalmud.Catalog
/-! 43b:1–8. The flags mark a Shabbat or festival, certainty that Shabbat limits apply by Torah law, and a Sunday. Elijah, who must herald the Messiah, does not come on Shabbat or festivals, so wine is permitted then and forbidden on weekdays. If Shabbat limits were certain Sunday would be permitted; this tanna is unsure whether they apply, and rules strictly. -/
namespace Talmud.NaziriteUntilTheSonOfDavid
open Catalog

def paragraph1 : List String := ["ואסור", "לשתות", "יין", "כל", "ימות", "החול"]
def paragraph2 : List String := ["אי", "אמרת", "בשלמא", "יש", "תחומין", "היינו", "דבשבתות", "ובימים", "טובים", "מותר", "אלא", "אי", "אמרת", "אין", "תחומין", "בשבתות", "ובימים", "טובים", "אמאי", "מותר"]
def paragraph3 : List String := ["שאני", "התם", "דאמר", "קרא", "(מלאכי", "ג,", "כג)", "הנה", "אנכי", "שולח", "לכם", "את", "אליה", "הנביא", "וגו'", "והא", "לא", "אתא", "אליהו", "מאתמול"]
def paragraph4 : List String := ["אי", "הכי", "בחול", "כל", "יומא", "ויומא", "נמי", "לישתרי", "דהא", "לא", "אתא", "אליהו", "מאתמול", "אלא", "אמרינן", "לבית", "דין", "הגדול", "אתא", "הכא", "נמי", "לימא", "לבית", "דין", "הגדול", "אתא"]
def paragraph5 : List String := ["כבר", "מובטח", "להן", "לישראל", "שאין", "אליהו", "בא", "לא", "בערבי", "שבתות", "ולא", "בערבי", "ימים", "טובים", "מפני", "הטורח"]
def paragraph6 : List String := ["קא", "סלקא", "דעתך", "מדאליהו", "לא", "אתא", "משיח", "נמי", "לא", "אתי", "במעלי", "שבתא", "לישתרי", "אליהו", "לא", "אתי", "משיח", "אתי", "דכיון", "דאתי", "משיחא", "הכל", "עבדים", "הן", "לישראל"]
def paragraph7 : List String := ["בחד", "בשבא", "לישתרי", "לפשוט", "מינה", "דאין", "תחומין", "דאי", "יש", "תחומין", "בחד", "בשבא", "לישתרי", "דלא", "אתא", "אליהו", "בשבת"]
def paragraph8 : List String := ["האי", "תנא", "ספוקי", "מספקא", "ליה", "אי", "יש", "תחומין", "או", "אין", "תחומין", "ולחומרא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayDrink (holyDay techuminCertain sunday : Bool) := holyDay || (sunday && techuminCertain)

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 38).take 2 = ["אליה", "הנביא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 0).take 6 = ["ואסור", "לשתות", "יין", "כל", "ימות", "החול"]) ∧
    (mayDrink true t s = true ∧ mayDrink false t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t s : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 130).take 5 = ["האי", "תנא", "ספוקי", "מספקא", "ליה"]) ∧
    (mayDrink false t s = true ↔ (t = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.NaziriteUntilTheSonOfDavid
