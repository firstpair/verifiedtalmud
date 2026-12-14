import VerifiedTalmud.Catalog
/-! 4b:6–8. Count the verse about appearing and the verse about eating once each. Let t be what a person can bear, h the weight of rebuke from flesh and blood and d that of divine rebuke. If the lesser already exceeds t, so does the greater. -/
namespace Talmud.VersesThatBroughtTears
open Catalog

def paragraph6 : List String := ["רב", "הונא", "כי", "מטי", "להאי", "קרא", "יראה", "יראה", "בכי", "אמר", "עבד", "שרבו", "מצפה", "לו", "לראותו", "יתרחק", "ממנו", "דכתיב", "כי", "תבואו", "לראות", "פני", "מי", "בקש", "זאת", "מידכם", "רמוס", "חצרי"]
def paragraph7 : List String := ["רב", "הונא", "כי", "מטי", "להאי", "קרא", "בכי", "(דברים", "כז,", "ז)", "וזבחת", "שלמים", "ואכלת", "שם", "עבד", "שרבו", "מצפה", "לאכול", "על", "שלחנו", "יתרחק", "ממנו", "דכתיב", "(ישעיהו", "א,", "יא)", "למה", "לי", "רוב", "זבחיכם", "יאמר", "ה'"]
def paragraph8 : List String := ["ר'", "אלעזר", "כי", "מטי", "להאי", "קרא", "בכי", "(בראשית", "מה,", "ג)", "ולא", "יכלו", "אחיו", "לענות", "אתו", "כי", "נבהלו", "מפניו", "ומה", "תוכחה", "של", "בשר", "ודם", "כך", "תוכחה", "של", "הקדוש", "ברוך", "הוא", "על", "אחת", "כמה", "וכמה", "רבי", "אלעזר", "כי", "מטי", "להאי", "קרא", "בכי", "(שמואל", "א", "כח,", "טו)", "ויאמר", "שמואל", "אל", "שאול", "למה", "הרגזתני", "להעלות", "אותי", "ומה", "שמואל", "הצדיק", "היה", "מתיירא", "מן", "הדין", "אנו", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 61).take 1 = ["אלעזר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 3 = ["לראותו", "יתרחק", "ממנו"] ∧
     (words.drop 44).take 6 = ["מצפה", "לאכול", "על", "שלחנו", "יתרחק", "ממנו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t h d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 78).take 15 = ["ומה", "תוכחה", "של", "בשר", "ודם", "כך", "תוכחה", "של", "הקדוש", "ברוך", "הוא", "על", "אחת", "כמה", "וכמה"]) ∧
    (h ≤ d → t < h → t < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.VersesThatBroughtTears
