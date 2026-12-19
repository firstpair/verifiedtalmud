import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2a:1–2, 2a:5–6, 2a:9–11. Fix a non-Jewish share in the animal or offspring as described. Without a penalty this blocks firstborn liability even when there is a Jewish interest. The Jewish owner retains the underlying animal. A proposed fine would change the result despite the caretaker’s share. In the discussion following the distinct concessions for an injured animal and a horse, only Rabbi Yehuda’s extension is at issue. Unreported disagreement looks identical to agreement. -/
namespace Talmud.SharedDonkeyAndSilence
open Catalog

def paragraph1 : List String := ["מתני׳", "הלוקח", "עובר", "חמורו", "של", "עובד", "כוכבים", "והמוכר", "לו", "אע\"פ", "שאינו", "רשאי", "המשתתף", "לו", "והמקבל", "הימנו", "והנותן", "לו", "בקבלה", "פטור", "מן", "הבכורה", "שנאמר", "בישראל", "אבל", "לא", "באחרים:"]
def paragraph2 : List String := ["גמ׳", "כל", "הני", "למה", "לי"]
def paragraph5 : List String := ["והמקבל", "ל\"ל", "משום", "דקא", "בעי", "למיתני", "והנותן", "לו", "בקבלה"]
def paragraph6 : List String := ["והנותן", "לו", "בקבלה", "למה", "לי", "איצטריך", "סד\"א", "הואיל", "ועיקר", "בהמה", "דישראל", "היא", "ליקנסיה", "דלמא", "אתי", "לאיחלופי", "בבהמה", "אחריתי", "קמשמע", "לן"]
def paragraph9 : List String := ["ת\"ש", "והמוכר", "לו", "אף", "על", "פי", "שאינו", "רשאי", "ולא", "פליג", "ר'", "יהודה"]
def paragraph10 : List String := ["וליטעמיך", "המשתתף", "לו", "והמקבל", "ממנו", "והנותן", "לו", "בקבלה", "דלא", "קתני", "הכי", "נמי", "דלא", "פליג"]
def paragraph11 : List String := ["אלא", "פליג", "ולא", "קתני", "ה\"נ", "פליג", "ולא", "קתני:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context2ap7 : List String := ["תנן", "התם", "ר'", "יהודה", "מתיר", "בשבורה", "בן", "בתירא", "מתיר", "בסוס"]
def context2ap8 : List String := ["איבעיא", "להו", "עובר", "מה", "לי", "א\"ר", "יהודה", "טעמא", "דר'", "יהודה", "התם", "דשרי", "משום", "דשבורה", "עובר", "נמי", "שבור", "הוא", "או", "דלמא", "שבורה", "לאו", "היינו", "אורחיה", "אבל", "עובר", "כיון", "דהיינו", "אורחיה", "לאו", "שבור", "הוא"]
def due (israelite otherShare fine : Bool) := israelite && (!otherShare || fine)
def printed (dissents included : Bool) := dissents && included
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2ap7.drop 2).take 4 = ["ר'", "יהודה", "מתיר", "בשבורה"]) else
  if p = «ben-beteira-horse-sale» then decide ((context2ap7.drop 6).take 4 = ["בן", "בתירא", "מתיר", "בסוס"]) else
  false

theorem partialInterest (jewish : Bool) :
    ((words.drop 12).take 2 = ["המשתתף", "לו"] ∧
     (words.drop 28).take 4 = ["כל", "הני", "למה", "לי"]) ∧
    (due jewish true false = false) := by
  refine ⟨by decide, ?_⟩
  cases jewish <;> decide

theorem proposedPenalty  :
    ((words.drop 34).take 4 = ["משום", "דקא", "בעי", "למיתני"] ∧
     (words.drop 53).take 1 = ["ליקנסיה"]) ∧
    (due true true true ≠ due true true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem unreportedDissent  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ben-beteira-horse-sale» = true ∧
     (words.drop 69).take 4 = ["ולא", "פליג", "ר'", "יהודה"] ∧
     (words.drop 83).take 4 = ["הכי", "נמי", "דלא", "פליג"] ∧
     (words.drop 87).take 4 = ["אלא", "פליג", "ולא", "קתני"]) ∧
    (((context2ap8.drop 14).take 4 = ["עובר", "נמי", "שבור", "הוא"]) ∧ (printed true false = printed false true ∧ printed true true ≠ printed true false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharedDonkeyAndSilence
