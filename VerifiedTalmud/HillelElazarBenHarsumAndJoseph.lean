import VerifiedTalmud.Catalog
/-! 35b:11–13. Excuse 1 is poverty, 2 wealth, 3 beauty and the evil inclination. The flag says the exemplar surpassed the one judged in the trait he pleads. No one was more handsome than Joseph, whom Potiphar’s wife tempted daily. Codes for the exemplar: 1 Hillel, who condemns the poor; 2 Rabbi Elazar ben Ḥarsum, who condemns the rich; 3 Joseph, who condemns the wicked. -/
namespace Talmud.HillelElazarBenHarsumAndJoseph
open Catalog

def paragraph11 : List String := ["רשע", "אומרים", "לו", "מפני", "מה", "לא", "עסקת", "בתורה", "אם", "אמר", "נאה", "הייתי", "וטרוד", "ביצרי", "הייתי", "אומרים", "לו", "כלום", "נאה", "היית", "מיוסף", "אמרו", "עליו", "על", "יוסף", "הצדיק", "בכל", "יום", "ויום", "היתה", "אשת", "פוטיפר", "משדלתו", "בדברים", "בגדים", "שלבשה", "לו", "שחרית", "לא", "לבשה", "לו", "ערבית", "בגדים", "שלבשה", "לו", "ערבית", "לא", "לבשה", "לו", "שחרית"]
def paragraph12 : List String := ["אמרה", "לו", "השמע", "לי", "אמר", "לה", "לאו", "אמרה", "לו", "הריני", "חובשתך", "בבית", "האסורין", "אמר", "לה", "(תהלים", "קמו,", "ז)", "ה'", "מתיר", "אסורים", "הריני", "כופפת", "קומתך", "(תהלים", "קמו,", "ח)", "ה'", "זוקף", "כפופים", "הריני", "מסמא", "את", "עיניך", "(תהלים", "קמו,", "ח)", "ה'", "פוקח", "עורים", "נתנה", "לו", "אלף", "ככרי", "כסף", "לשמוע", "אליה", "לשכב", "אצלה", "להיות", "עמה", "ולא", "רצה", "לשמוע", "אליה"]
def paragraph13 : List String := ["לשכב", "אצלה", "בעוה\"ז", "להיות", "עמה", "לעוה\"ב", "נמצא", "הלל", "מחייב", "את", "העניים", "רבי", "אלעזר", "בן", "חרסום", "מחייב", "את", "העשירים", "יוסף", "מחייב", "את", "הרשעים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev answered (excuse : Nat) (exemplarExceeds : Bool) : Bool := decide (1 ≤ excuse) && decide (excuse ≤ 3) && exemplarExceeds
abbrev exemplar (excuse : Nat) : Nat := if excuse = 1 then 1 else if excuse = 2 then 2 else if excuse = 3 then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 17).take 4 = ["כלום", "נאה", "היית", "מיוסף"]) else
  if p = «rabbi-elazar-b-charsum» then decide ((words.drop 116).take 5 = ["רבי", "אלעזר", "בן", "חרסום", "מחייב"]) else
  if p = «hillel» then decide ((words.drop 111).take 3 = ["נמצא", "הלל", "מחייב"]) else
  false

theorem textualCase  :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 17).take 4 = ["כלום", "נאה", "היית", "מיוסף"]) ∧
    (answered 3 true = true ∧ answered 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 111).take 5 = ["נמצא", "הלל", "מחייב", "את", "העניים"]) ∧
    (exemplar 1 = 1 ∧ exemplar 2 = 2 ∧ exemplar 3 = 3 ∧ exemplar 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HillelElazarBenHarsumAndJoseph
