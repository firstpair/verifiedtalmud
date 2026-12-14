import VerifiedTalmud.Catalog
/-! 45a:10–15. Measure in human heights. The structure is two and his own stature adds one. Pushing and stoning each receive a source. -/
namespace Talmud.StoningPlaceHeight
open Catalog

def paragraph10 : List String := ["מתני׳", "בית", "הסקילה", "היה", "גובה", "שתי", "קומות", "אחד", "מן", "העדים", "דוחפו", "על", "מתניו", "נהפך", "על", "לבו", "הופכו", "על", "מתניו", "ואם", "מת", "בה", "יצא"]
def paragraph11 : List String := ["ואם", "לאו", "השני", "נוטל", "את", "האבן", "ונותנו", "על", "לבו", "אם", "מת", "בה", "יצא", "ואם", "לאו", "רגימתו", "בכל", "ישראל", "שנאמר", "(דברים", "יז,", "ז)", "יד", "העדים", "תהיה", "בו", "בראשונה", "להמיתו", "ויד", "כל", "העם", "באחרונה:"]
def paragraph12 : List String := ["גמ׳", "תנא", "וקומה", "שלו", "הרי", "כאן", "שלש", "ומי", "בעינן", "כולי", "האי", "ורמינהו", "מה", "בור", "שהוא", "כדי", "להמית", "עשרה", "טפחים", "אף", "כל", "כדי", "להמית", "עשרה", "טפחים"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה", "אי", "הכי", "ליגבהיה", "טפי", "משום", "דמינוול:"]
def paragraph14 : List String := ["אחד", "מן", "העדים", "דוחפו:", "תנו", "רבנן", "מניין", "שבדחייה", "ת\"ל", "(שמות", "יט,", "יג)", "ירה", "ומנין", "שבסקילה", "ת\"ל", "סקל"]
def paragraph15 : List String := ["ומנין", "שבסקילה", "ובדחייה", "ת\"ל", "(שמות", "יט,", "יג)", "סקל", "יסקל", "או", "ירה", "יירה", "ומנין", "שאם", "מת", "בדחייה", "יצא", "תלמוד", "לומר", "או", "ירה", "יירה", "מניין", "שאף", "לדורות", "כן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 82).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 84).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (h s : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 1).take 6 = ["בית", "הסקילה", "היה", "גובה", "שתי", "קומות"] ∧
     (words.drop 57).take 5 = ["וקומה", "שלו", "הרי", "כאן", "שלש"]) ∧
    (h = 2 → s = 1 → h + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p q : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 111).take 2 = ["מניין", "שבדחייה"] ∧
     (words.drop 118).take 2 = ["ומנין", "שבסקילה"]) ∧
    (p = 1 → q = 1 → p + q = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StoningPlaceHeight
