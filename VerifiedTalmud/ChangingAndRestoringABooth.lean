import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:1–3, 27b:4, 27b:6–7, 27b:14. For a continuing obligation classify restoration as retaining the original identity. The dispute between Rabbi Eliezer and the Rabbis survives only for a new choice. Rabbi Eliezer compares another person’s booth to a borrowed lulav on the first day. Under the other interpretation, theft is still excluded. For a new booth in mid-festival, the exception for conversion or coming of age changes only the restrictive rule. The response distinguishes lasting attachment from the intended removal of the sheet. Compare applying the shutter restriction unconditionally with limiting it to a lasting addition. -/
namespace Talmud.ChangingAndRestoringABooth
open Catalog

def paragraph1 : List String := ["אין", "יוצאין", "מסוכה", "לסוכה", "ואין", "עושין", "סוכה", "בחולו", "של", "מועד", "וחכמים", "אומרים", "יוצאין", "מסוכה", "לסוכה", "ועושין", "סוכה", "בחולו", "של", "מועד", "ושוין", "שאם", "נפלה", "שחוזר", "ובונה", "בחולו", "של", "מועד"]
def paragraph2 : List String := ["מ\"ט", "דר'", "אליעזר", "אמר", "קרא", "(דברים", "טז,", "יג)", "חג", "הסוכות", "תעשה", "לך", "שבעת", "ימים", "עשה", "סוכה", "הראויה", "לשבעה", "ורבנן", "הכי", "קאמר", "רחמנא", "עשה", "סוכה", "בחג"]
def paragraph3 : List String := ["ושוין", "שאם", "נפלה", "שחוזר", "ובונה", "אותה", "בחולו", "של", "מועד", "פשיטא", "מהו", "דתימא", "האי", "אחריתי", "היא", "ואינה", "לשבעה", "קמ\"ל"]
def paragraph4 : List String := ["תניא", "ר'", "אליעזר", "אומר", "כשם", "שאין", "אדם", "יוצא", "ידי", "חובתו", "ביום", "טוב", "הראשון", "של", "חג", "בלולבו", "של", "חבירו", "דכתיב", "(ויקרא", "כג,", "מ)", "ולקחתם", "לכם", "ביום", "הראשון", "פרי", "עץ", "הדר", "כפות", "תמרים", "משלכם", "כך", "אין", "אדם", "יוצא", "ידי", "חובתו", "בסוכתו", "של", "חבירו", "דכתיב", "חג", "הסוכות", "תעשה", "לך", "שבעת", "ימים", "משלך"]
def paragraph6 : List String := ["ורבנן", "האי", "לך", "מאי", "דרשי", "ביה", "מיבעי", "ליה", "למעוטי", "גזולה", "אבל", "שאולה", "כתיב", "כל", "האזרח"]
def paragraph7 : List String := ["ור'", "אליעזר", "האי", "כל", "האזרח", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לגר", "שנתגייר", "בינתים", "וקטן", "שנתגדל", "בינתים", "ורבנן", "כיון", "שאמרו", "עושין", "סוכה", "בחולו", "של", "מועד", "לא", "אצטריך", "קרא"]
def paragraph14 : List String := ["ותיפשוט", "ליה", "מדידיה", "דתנן", "פקק", "החלון", "ר'", "אליעזר", "אומר", "בזמן", "שקשור", "ותלוי", "פוקקין", "בו", "ואם", "לאו", "אין", "פוקקין", "בו", "וחכמים", "אומרים", "בין", "כך", "ובין", "כך", "פוקקין"]
def context27ap14 : List String := ["תניא", "ר'", "אליעזר", "אומר"]
def context27bp5 : List String := ["וחכמים", "אומרים", "אע\"פ", "שאמרו", "אין", "אדם", "יוצא", "ידי", "חובתו", "ביום", "טוב", "הראשון", "בלולבו", "של", "חבירו", "אבל", "יוצא", "ידי", "חובתו", "בסוכתו", "של", "חבירו", "דכתיב", "(ויקרא", "כג,", "מב)", "כל", "האזרח", "בישראל", "ישבו", "בסוכות", "מלמד", "שכל", "ישראל", "ראוים", "לישב", "בסוכה", "אחת"]
def context27bp10 : List String := ["ת\"ר", "מעשה", "בר'", "אליעזר", "ששבת", "בגליל", "העליון", "בסוכתו", "של", "יוחנן", "ברבי", "אלעאי", "בקיסרי", "ואמרי", "לה", "בקיסריון", "והגיע", "חמה", "לסוכה", "אמר", "לו", "מהו", "שאפרוש", "עליה", "סדין", "אמר", "לו", "אין", "לך", "כל", "שבט", "ושבט", "מישראל", "שלא", "העמיד", "ממנו", "שופט"]
def context27bp11 : List String := ["הגיע", "חמה", "לחצי", "הסוכה", "אמר", "לו", "מהו", "שאפרוש", "עליה", "סדין", "אמר", "לו", "אין", "לך", "כל", "שבט", "ושבט", "מישראל", "שלא", "יצאו", "ממנו", "נביאים", "שבט", "יהודה", "ובנימין", "העמידו", "מלכים", "על", "פי", "נביאים", "הגיע", "חמה", "למרגלותיו", "של", "ר'", "אליעזר", "נטל", "יוחנן", "סדין", "ופירש", "עליה", "הפשיל", "ר'", "אליעזר", "טליתו", "לאחוריו", "ויצא", "לא", "מפני", "שהפליגו", "בדברים", "אלא", "מפני", "שלא", "אמר", "דבר", "שלא", "שמע", "מפי", "רבו", "לעולם"]
def context28ap1 : List String := ["התם", "הוא", "דמבטל", "אבל", "הכא", "דלא", "מבטל", "לא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph14

def admitted (strict rebuilt newDuty : Bool) := !strict || rebuilt || newDuty
def ownTest (strict own stolen : Bool) := !stolen && (own || !strict)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context27ap14.drop 1).take 2 = ["ר'", "אליעזר"]) else
  if p = «yohanan-son-of-elai» then decide ((context27bp10.drop 9).take 3 = ["יוחנן", "ברבי", "אלעאי"]) else
  false

theorem sameStructure (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 8 = ["ושוין", "שאם", "נפלה", "שחוזר", "ובונה", "בחולו", "של", "מועד"] ∧
     (words.drop 42).take 4 = ["עשה", "סוכה", "הראויה", "לשבעה"] ∧
     (words.drop 63).take 5 = ["מהו", "דתימא", "האי", "אחריתי", "היא"]) ∧
    (admitted true r false ≠ admitted false r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem borrowing (o s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context27bp5.drop 15).take 7 = ["אבל", "יוצא", "ידי", "חובתו", "בסוכתו", "של", "חבירו"] ∧
     (words.drop 75).take 14 = ["כשם", "שאין", "אדם", "יוצא", "ידי", "חובתו", "ביום", "טוב", "הראשון", "של", "חג", "בלולבו", "של", "חבירו"] ∧
     (words.drop 103).take 9 = ["כך", "אין", "אדם", "יוצא", "ידי", "חובתו", "בסוכתו", "של", "חבירו"]) ∧
    (ownTest true o s ≠ ownTest false o s ↔ o = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem newObligation (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 126).take 9 = ["מיבעי", "ליה", "למעוטי", "גזולה", "אבל", "שאולה", "כתיב", "כל", "האזרח"] ∧
     (words.drop 145).take 6 = ["לגר", "שנתגייר", "בינתים", "וקטן", "שנתגדל", "בינתים"]) ∧
    (admitted s false true ≠ admitted s false false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem temporarySheet (fixed tied hanging : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «yohanan-son-of-elai» = true ∧
     (context27bp11.drop 36).take 5 = ["נטל", "יוחנן", "סדין", "ופירש", "עליה"] ∧
     (context28ap1.drop 0).take 8 = ["התם", "הוא", "דמבטל", "אבל", "הכא", "דלא", "מבטל", "לא"] ∧
     (words.drop 166).take 2 = ["פקק", "החלון"] ∧
     (words.drop 171).take 5 = ["בזמן", "שקשור", "ותלוי", "פוקקין", "בו"]) ∧
    ((fixed && !(tied && hanging)) ≠ !(tied && hanging) ↔ fixed = false ∧ (tied = false ∨ hanging = false)) := by
  refine ⟨by decide, ?_⟩
  cases fixed <;> cases tied <;> cases hanging <;> decide

end Talmud.ChangingAndRestoringABooth
