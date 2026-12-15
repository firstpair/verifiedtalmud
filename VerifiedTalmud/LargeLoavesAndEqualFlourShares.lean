import VerifiedTalmud.Catalog
/-! 15a:6–10. Use the two ephahs and split their twenty tenths equally. The unleavened half is shared among three kinds, each receiving a positive part. Limit the options to thanksgiving bread for Jerusalem and the meal-offering remainder for the courtyard. -/
namespace Talmud.LargeLoavesAndEqualFlourShares
open Catalog

def paragraph6 : List String := ["ובשתי", "תודות:", "תנא", "שתי", "תודות", "שאמרו", "בלחמן", "ולא", "בבשרן", "מנהני", "מילי", "אמר", "רב", "חסדא", "דאמר", "קרא", "(נחמיה", "יב,", "לא)", "ואעמידה", "שתי", "תודות", "גדולות", "ותהלוכות", "לימין", "מעל", "לחומה"]
def paragraph7 : List String := ["מאי", "גדולות", "אילימא", "ממין", "גדול", "ממש", "נימא", "פרים", "אלא", "גדולות", "במינן"]
def paragraph8 : List String := ["מי", "איכא", "חשיבותא", "קמי", "שמיא", "והתניא", "נאמר", "בעולת", "בהמה", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחח", "בעולת", "העוף", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחח", "במנחה", "(ויקרא", "ב,", "ב)", "אשה", "ריח", "ניחח", "מלמד", "שאחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "את", "לבו", "לאביו", "שבשמים"]
def paragraph9 : List String := ["אלא", "גדולה", "שבתודה", "ומאי", "ניהו", "חמץ", "דתנן", "התודה", "היתה", "באה", "מן", "חמש", "סאין", "ירושלמיו'", "שהן", "שש", "מדבריות", "שהן", "שתי", "איפות", "והאיפה", "שלש", "סאין", "עשרים", "עשרון", "עשרה", "לחמץ", "ועשרה", "למצה", "ובמצה", "שלשה", "מינין", "חלות", "רקיקין", "ורבוכה"]
def paragraph10 : List String := ["אמר", "רמי", "בר", "חמא", "אין", "העזרה", "מתקדשת", "אלא", "בשירי", "מנחה", "מאי", "טעמא", "כירושלים", "מה", "ירושלים", "דבר", "הנאכל", "בה", "מקדשה", "אף", "עזרה", "דבר", "הנאכל", "בה", "מקדשה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev tenths (ephahs : Nat) := 10 * ephahs
abbrev eligible (courtyard remainder : Bool) := courtyard == remainder

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  if p = «rami-b-hama» then decide ((words.drop 115).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 11).take 5 = ["אמר", "רב", "חסדא", "דאמר", "קרא"] ∧
     (words.drop 19).take 4 = ["ואעמידה", "שתי", "תודות", "גדולות"] ∧
     (words.drop 79).take 6 = ["אלא", "גדולה", "שבתודה", "ומאי", "ניהו", "חמץ"] ∧
     (words.drop 93).take 15 = ["שהן", "שש", "מדבריות", "שהן", "שתי", "איפות", "והאיפה", "שלש", "סאין", "עשרים", "עשרון", "עשרה", "לחמץ", "ועשרה", "למצה"]) ∧
    (2 * 3 = 6 ∧ tenths 2 = 10+10 ∧ ∀ a b c : Nat, 0 < a → 0 < b → 0 < c → a+b+c = 10 → a < 10 ∧ b < 10 ∧ c < 10) := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl,rfl,?_⟩; omega

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 114).take 10 = ["אמר", "רמי", "בר", "חמא", "אין", "העזרה", "מתקדשת", "אלא", "בשירי", "מנחה"] ∧
     (words.drop 133).take 6 = ["אף", "עזרה", "דבר", "הנאכל", "בה", "מקדשה"]) ∧
    (eligible true r = true ↔ eligible false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LargeLoavesAndEqualFlourShares
