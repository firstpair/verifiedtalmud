import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:8, 24a:12–14. In Abaye’s proposal Rabbi Elazar already supplies an eating prohibition. Test the attempted transfer of burning with the warning against benefit, retaining the express restriction to leftovers in this comparison. Model two checks for reassigning the expression to benefit. The eating rule is independently supplied and its warning rests on the textual link with tithe. Keep burning confined as before. -/
namespace Talmud.ReassigningTheWarningWithoutTheFire
open Catalog

def paragraph8 : List String := ["אי", "מה", "כאן", "בשריפה", "אף", "כל", "איסורין", "שבתורה", "בשריפה", "אמר", "קרא", "הנותר", "הנותר", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]
def paragraph12 : List String := ["וכי", "תימא", "אין", "מזהירין", "מן", "הדין", "הקישא", "הוא", "דכתיב", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "מעשר", "דגנך", "תירושך", "ויצהרך", "ובכורות", "בקרך", "וגו'"]
def paragraph13 : List String := ["מה", "תלמוד", "לומר", "לא", "יאכל", "אם", "אינו", "ענין", "לגופו", "תנהו", "ענין", "לכל", "איסורין", "שבתורה", "ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "להנאה"]
def paragraph14 : List String := ["אי", "מה", "כאן", "בשריפה", "אף", "כל", "איסורין", "שבתורה", "בשריפה", "אמר", "קרא", "הנותר", "הנותר", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]
def context24ap7 : List String := ["אמר", "אביי", "לעולם", "מקרא", "קמא", "ואיפוך", "דליכתוב", "באש", "תשרף", "ולא", "בעי", "לא", "תאכל", "מה", "תלמוד", "לומר", "לא", "תאכל", "אם", "אינו", "ענין", "לגופו", "דנפקא", "ליה", "מדרבי", "אלעזר", "תנהו", "ענין", "לכל", "איסורין", "שבתורה", "ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]
def context24ap10 : List String := ["אלא", "אמר", "רב", "פפא", "מהכא", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף", "שאין", "תלמוד", "לומר", "לא", "יאכל", "מה", "תלמוד", "לומר", "לא", "יאכל"]
def context24ap11 : List String := ["אם", "אינו", "ענין", "לגופו", "דהא", "נפקא", "ליה", "מקל", "וחומר", "ממעשר", "הקל", "ומה", "מעשר", "הקל", "אמרה", "תורה", "(דברים", "כו,", "יד)", "לא", "בערתי", "ממנו", "בטמא", "בשר", "קדש", "חמור", "לא", "כל", "שכן"]
def words : List String := paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph14

def extendFire (leftover broad : Bool) := leftover || broad
def freeWarning (linked eatingKnown : Bool) := linked && eatingKnown

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context24ap7.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((context24ap7.drop 22).take 4 = ["דנפקא", "ליה", "מדרבי", "אלעזר"]) else
  if p = «rav-pappa» then decide ((context24ap10.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem narrowFire (l b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (context24ap7.drop 35).take 4 = ["תנהו", "ענין", "לאיסור", "הנאה"] ∧
     (words.drop 12).take 7 = ["הנותר", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]) ∧
    (extendFire l b ≠ l ↔ l = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem linkedWarning (e h : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context24ap11.drop 7).take 4 = ["מקל", "וחומר", "ממעשר", "הקל"] ∧
     (words.drop 21).take 6 = ["אין", "מזהירין", "מן", "הדין", "הקישא", "הוא"] ∧
     (words.drop 56).take 7 = ["ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "להנאה"] ∧
     (words.drop 75).take 2 = ["הנותר", "בשריפה"]) ∧
    ((freeWarning true e ≠ freeWarning h e) ↔ e = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.ReassigningTheWarningWithoutTheFire
