import VerifiedTalmud.Catalog
/-! 40b:3, 40b:19. Use the three comparisons made in this objection only, concerning property, the named penalty and prior warning. They distinguish every pair. The answer instead invokes the shared expression for thorough inquiry. Hold identification and the victim question fixed. Group acknowledgment and explicit acceptance of consequences together. The warning whose source Ulla discusses must be followed by that response and the stated timing for this sequence. -/
namespace Talmud.DifferentCasesAndCommonInquiry
open Catalog

def paragraph3 : List String := ["עיר", "הנדחת", "להנך", "תרתי", "לא", "דמיא", "שכן", "ממונן", "פלט", "ע\"ז", "להנך", "תרתי", "לא", "דמיא", "שכן", "בסייף", "עדים", "זוממין", "להנך", "תרתי", "לא", "דמיא", "שכן", "צריכים", "התראה"]
def paragraph19 : List String := ["מכירים", "אתם", "אותו:", "תנו", "רבנן", "מכירים", "אתם", "אותו", "נכרי", "הרג", "ישראל", "הרג", "התריתם", "בו", "קיבל", "עליו", "התראה", "התיר", "עצמו", "למיתה", "המית", "בתוך", "כדי", "דיבור"]
def context40bp4 : List String := ["בהיטב", "היטב", "ילפינן", "מהדדי", "וגזירה", "שוה", "מופנה", "דאי", "לא", "מופנה", "איכא", "למיפרך", "לאיי", "אפנויי", "מופני", "מדהוה", "ליה", "למיכתב", "ודרשו", "וחקרו", "ושני", "קרא", "בדיבוריה", "בהיטב", "שמע", "מינה", "לאפנויי"]
def context40bp21 : List String := ["אמר", "עולא", "מניין", "להתראה", "מן", "התורה", "שנאמר", "(ויקרא", "כ,", "יז)", "ואיש", "אשר", "יקח", "את", "אחותו", "בת", "אביו", "או", "בת", "אמו", "וראה", "את", "ערותה", "אטו", "בראייה", "תליא", "מילתא", "אלא", "עד", "שיראוהו", "טעמו", "של", "דבר", "אם", "אינו", "ענין", "לכרת"]
def words : List String := paragraph3 ++ paragraph19

inductive CaseKind where
  | city | individual | witnesses
  deriving DecidableEq
def distinctions (c : CaseKind) :=
  (decide (c ≠ .city), decide (c ≠ .individual), decide (c ≠ .witnesses))
def sufficientWarning (givenNotice accepted immediate : Bool) :=
  givenNotice && accepted && immediate

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context40bp21.drop 0).take 6 = ["אמר", "עולא", "מניין", "להתראה", "מן", "התורה"]) else
  false

theorem separateProfiles (x y : CaseKind) :
    ((context40bp4.drop 0).take 4 = ["בהיטב", "היטב", "ילפינן", "מהדדי"] ∧
     (words.drop 0).take 6 = ["עיר", "הנדחת", "להנך", "תרתי", "לא", "דמיא"] ∧
     (words.drop 9).take 5 = ["ע\"ז", "להנך", "תרתי", "לא", "דמיא"] ∧
     (words.drop 16).take 6 = ["עדים", "זוממין", "להנך", "תרתי", "לא", "דמיא"]) ∧
    (distinctions x = distinctions y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem warningSequence (w a t : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 37).take 12 = ["התריתם", "בו", "קיבל", "עליו", "התראה", "התיר", "עצמו", "למיתה", "המית", "בתוך", "כדי", "דיבור"]) ∧
    (sufficientWarning w a t ≠ w ↔ w = true ∧ (a = false ∨ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> cases t <;> decide

end Talmud.DifferentCasesAndCommonInquiry
