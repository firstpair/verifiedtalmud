import VerifiedTalmud.Catalog
/-! 7b:6–7, 7b:8–9, 7b:12, 7b:17–18, 7b:21. For ordinary commandments take the shared court and priest condition. Removal alone fails unless some of the rule is retained. The shared wording transfers the same condition. Given some cancellation, the retained part decides it. Apply the public rule outside the disputed idolatry case. Given inadvertence in action, an error of ruling is still required. An unlisted rule can be supplied by parallel in the cited example. Thus the omission leaves another attribution open. Given liability, enumerate ordinary person, ruler and anointed priest as mutually exclusive roles. The dispute concerns the trigger and leaves the offering common. -/
namespace Talmud.PartialRulingAndPriest
open Catalog

def paragraph6 : List String := ["שאין", "בית", "דין", "חייבין", "עד", "שיורו", "לבטל", "מקצת", "ולקיים", "מקצת", "וכו':", "מנלן", "דעד", "שיורו", "לבטל", "מקצת", "ולקיים", "מקצת", "כדאמרינן", "באידך", "פירקין", "ונעלם", "דבר", "דבר", "ולא", "כל", "הגוף:"]
def paragraph7 : List String := ["וכן", "המשיח:", "מנלן", "דכתי'", "(ויקרא", "ד,", "ג)", "לאשמת", "העם", "הרי", "משיח", "כצבור:"]
def paragraph8 : List String := ["ולא", "בעבודת", "כוכבים", "כו':", "מנלן", "דתנו", "רבנן", "לפי", "שיצאה", "עבודת", "כוכבים", "לדון", "בעצמה", "יכול", "יהו", "חייבין", "על", "עקירת", "מצוה", "כולה"]
def paragraph9 : List String := ["נאמר", "כאן", "מעיני", "ונאמר", "להלן", "מעיני", "מה", "להלן", "בב\"ד", "אף", "כאן", "נמי", "בב\"ד", "ומה", "להלן", "דבר", "ולא", "כל", "הגוף", "אף", "כאן", "נמי", "דבר", "ולא", "כל", "הגוף:"]
def paragraph12 : List String := ["וכן", "המשיח:", "מנלן", "דכתיב", "לאשמת", "העם", "הרי", "משיח", "כצבור:"]
def paragraph17 : List String := ["ותסברא", "בזדונו", "כרת", "ובשגגתו", "חטאת", "מי", "קתני"]
def paragraph18 : List String := ["אלא", "תני", "הא", "הוא", "הדין", "להא", "ה\"נ", "תנא", "הא", "והוא", "הדין", "להא"]
def paragraph21 : List String := ["ושוין", "שבשעירה", "כיחיד", "מנלן", "דאמר", "קרא", "ואם", "נפש", "אחת", "אחד", "יחיד", "ואחד", "נשיא", "ואחד", "משיח", "כולם", "בכלל", "נפש", "אחת", "הן:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph17 ++ paragraph18 ++ paragraph21
def context7bp16 : List String := ["דתניא", "משיח", "בעבודת", "כוכבים", "רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר", "ושוין", "שבשעירה", "ושוין", "שאין", "מביא", "אשם", "תלוי"]
def context7bp11 : List String := ["גמ׳", "מנלן", "דתנו", "רבנן", "ישגו", "יכול", "יהו", "חייבין", "על", "שגגת", "מעשה", "ת\"ל", "ישגו", "ונעלם", "דבר", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה:"]
inductive Office where
  | ordinary | ruler | priest
  deriving DecidableEq
def partialLaw (remove retain : Bool) := remove && retain
def errorPair (ruling deed : Bool) := ruling && deed
def applicable (listed parallel : Bool) := listed || parallel
def sheGoat (personal : Bool) (_role : Office) := personal
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context7bp16.drop 4).take 4 = ["רבי", "אומר", "בשגגת", "מעשה"]) else
  false

theorem partOfLaw  :
    ((words.drop 6).take 4 = ["לבטל", "מקצת", "ולקיים", "מקצת"] ∧
     (words.drop 36).take 3 = ["הרי", "משיח", "כצבור:"]) ∧
    (partialLaw true false = false ∧ partialLaw true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem separateIdolatry (remains : Bool) :
    ((words.drop 56).take 3 = ["עקירת", "מצוה", "כולה"] ∧
     (words.drop 65).take 7 = ["מה", "להלן", "בב\"ד", "אף", "כאן", "נמי", "בב\"ד"]) ∧
    (partialLaw true remains = remains) := by
  refine ⟨by decide, ?_⟩
  cases remains <;> decide

theorem bothErrors (ruling : Bool) :
    ((words.drop 88).take 6 = ["דכתיב", "לאשמת", "העם", "הרי", "משיח", "כצבור:"]) ∧
    (((context7bp11.drop 15).take 9 = ["אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה:"]) ∧ (errorPair ruling true = ruling)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ruling <;> decide

theorem argumentFromSilence  :
    (inPassage «rabi» = true ∧
     (words.drop 95).take 6 = ["בזדונו", "כרת", "ובשגגתו", "חטאת", "מי", "קתני"] ∧
     (words.drop 108).take 5 = ["תנא", "הא", "והוא", "הדין", "להא"]) ∧
    (applicable false true = true ∧ applicable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oneSoul  :
    (inPassage «rabi» = true ∧
     (words.drop 122).take 6 = ["אחד", "יחיד", "ואחד", "נשיא", "ואחד", "משיח"]) ∧
    (sheGoat true .ordinary = true ∧ sheGoat true .ruler = true ∧ sheGoat true .priest = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialRulingAndPriest
