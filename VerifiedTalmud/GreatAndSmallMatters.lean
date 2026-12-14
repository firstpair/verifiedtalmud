import VerifiedTalmud.Catalog
/-! 28a:6–7. Count the speech of angels, of demons and of palm trees once each. Let t be a threshold, s the least disciple’s measure and g the greatest’s. The inference is stated before the report about Yonatan ben Uzziel. -/
namespace Talmud.GreatAndSmallMatters
open Catalog

def paragraph6 : List String := ["אמרו", "עליו", "על", "רבן", "יוחנן", "בן", "זכאי", "שלא", "הניח", "מקרא", "ומשנה", "גמרא", "הלכות", "ואגדות", "דקדוקי", "תורה", "ודקדוקי", "סופרים", "קלים", "וחמורים", "וגזרות", "שוות", "תקופות", "וגימטריאות", "שיחת", "מלאכי", "השרת", "ושיחת", "שדים", "ושיחת", "דקלים", "משלות", "כובסין", "משלות", "שועלים", "דבר", "גדול", "ודבר", "קטן"]
def paragraph7 : List String := ["דבר", "גדול", "מעשה", "מרכבה", "דבר", "קטן", "הויות", "דאביי", "ורבא", "לקיים", "מה", "שנאמר", "(משלי", "ח,", "כא)", "להנחיל", "אוהבי", "יש", "ואוצרותיהם", "אמלא", "וכי", "מאחר", "שקטן", "שבכולן", "כך", "גדול", "שבכולן", "על", "אחת", "כמה", "וכמה", "אמרו", "עליו", "על", "יונתן", "בן", "עוזיאל", "בשעה", "שיושב", "ועוסק", "בתורה", "כל", "עוף", "שפורח", "עליו", "מיד", "נשרף:"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 4).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «abaye» then decide ((words.drop 46).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 47).take 1 = ["ורבא"]) else
  if p = «rabbi-yonatan-b-uziel» then decide ((words.drop 73).take 3 = ["יונתן", "בן", "עוזיאל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 24).take 7 = ["שיחת", "מלאכי", "השרת", "ושיחת", "שדים", "ושיחת", "דקלים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s g : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 39).take 9 = ["דבר", "גדול", "מעשה", "מרכבה", "דבר", "קטן", "הויות", "דאביי", "ורבא"] ∧
     (words.drop 59).take 11 = ["וכי", "מאחר", "שקטן", "שבכולן", "כך", "גדול", "שבכולן", "על", "אחת", "כמה", "וכמה"]) ∧
    (s ≤ g → t ≤ s → t ≤ g) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GreatAndSmallMatters
