import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:7, 8b:13. Compare Rav Huna bar Taḥlifa’s report from Rava with the initial reversal for the co-wife only. The woman herself stays prohibited here. Rav Ashi subsequently raises a different reversal with Rav Kahana. Use Rabbi Yehuda HaNasi’s reading when the co-wife is otherwise eligible. Restrict the dual-choice test to levirate marriage. The Rabbis assign the wording another use in the next teaching of Rabbi Yosei bar Ḥanina. -/
namespace Talmud.TheContextOfTheCoWifeRestriction
open Catalog

def paragraph7 : List String := ["איפוך", "אנא", "במקום", "מצוה", "היא", "אסורה", "וצרתה", "מותרת", "ושלא", "במקום", "מצוה", "שתיהן", "אסורות", "א\"כ", "לא", "יאמר", "עליה"]
def paragraph13 : List String := ["ויבמה", "במקום", "ייבום", "הוא", "דאסירא", "צרה", "שלא", "במקום", "ייבום", "שריא", "צרה", "ורבנן", "האי", "ולקחה", "מאי", "עבדי", "ליה"]
def context8bp6 : List String := ["אלא", "אמר", "רב", "הונא", "בר", "תחליפא", "משמיה", "דרבא", "תרי", "קראי", "כתיבי", "כתיב", "אשה", "אל", "אחותה", "לא", "תקח", "לצרור", "וכתי'", "לגלות", "ערותה", "דחדא", "משמע", "הא", "כיצד", "במקום", "מצוה", "שתיהן", "אסורות", "שלא", "במקום", "מצוה", "היא", "אסורה", "וצרתה", "מותרת"]
def context8bp8 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "ממאי", "דהאי", "עליה", "לאיסורא", "דלמא", "להתירא", "וה\"ק", "רחמנא", "אשה", "אל", "אחותה", "לא", "תקח", "לצרור", "לא", "היא", "ולא", "צרתה", "שלא", "במקום", "עליה", "אבל", "במקום", "עליה", "שתיהן", "מותרות"]
def context8bp11 : List String := ["לצרור", "מפיק", "ליה", "רבי", "לכדרבי", "שמעון"]
def context8bp14 : List String := ["מיבעי", "להו", "לכדרבי", "יוסי", "בר", "חנינא", "דאמר", "רבי", "יוסי", "בר", "חנינא", "ולקחה", "מלמד", "שמגרשה", "בגט", "ומחזירה", "ויבמה", "על", "כרחה"]
def context8bp12 : List String := ["צרה", "הכא", "כתיב", "ה\"ק", "א\"כ", "לימא", "קרא", "ולקח", "מאי", "ולקחה", "כל", "היכא", "דאיכא", "תרי", "לקוחין", "דאי", "בעי", "נסיב", "האי", "ואי", "בעי", "נסיב", "האי", "שריא", "ואי", "לא", "תרוייהו", "אסירין"]
def words : List String := paragraph7 ++ paragraph13

def forbidden (duty reversed : Bool) := duty != reversed
def bothChoices (first second : Bool) := first && second

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-tahlifa» then decide ((context8bp6.drop 2).take 4 = ["רב", "הונא", "בר", "תחליפא"]) else
  if p = «rava» then decide ((context8bp6.drop 6).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-ashi» then decide ((context8bp8.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context8bp8.drop 3).take 2 = ["לרב", "כהנא"]) else
  if p = «rabi» then decide ((context8bp11.drop 1).take 3 = ["מפיק", "ליה", "רבי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context8bp14.drop 3).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem reverseReading (d : Bool) :
    (inPassage «rav-huna-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 2).take 6 = ["במקום", "מצוה", "היא", "אסורה", "וצרתה", "מותרת"]) ∧
    (forbidden d true ≠ forbidden d false ∧ forbidden d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem scopeOfChoice (duty relative : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context8bp12.drop 10).take 5 = ["כל", "היכא", "דאיכא", "תרי", "לקוחין"] ∧
     (words.drop 18).take 10 = ["במקום", "ייבום", "הוא", "דאסירא", "צרה", "שלא", "במקום", "ייבום", "שריא", "צרה"]) ∧
    ((duty && !bothChoices relative true) = true ↔ duty = true ∧ relative = false) := by
  refine ⟨by decide, ?_⟩
  cases duty <;> cases relative <;> decide

end Talmud.TheContextOfTheCoWifeRestriction
