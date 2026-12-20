import VerifiedTalmud.Catalog
/-! 56b:3, 56b:4, 56b:9. Represent only fitness as consideration in these cases. Proceeds do not carry the same bar here. The initial sale itself is not licensed by this test. Set aside whether the benefit consists in eating. Extending the bar to other benefits creates new exclusions exactly among noneating uses. Rabbi Abbahu cites Rabbi Elazar. The reply limits this inference to a phrase supplying the eating prohibition itself. If stoning already supplies it, the inference from that wording fails, leaving room for the separate discussion by Shimon ben Zoma. -/
namespace Talmud.ForbiddenBenefitAndTheOx
open Catalog

def paragraph3 : List String := ["מתני׳", "המקדש", "בערלה", "בכלאי", "הכרם", "בשור", "הנסקל", "ובעגלה", "ערופה", "בצפורי", "מצורע", "ובשער", "נזיר", "ופטר", "חמור", "ובשר", "בחלב", "וחולין", "שנשחטו", "בעזרה", "אינה", "מקודשת", "מכרן", "וקידש", "בדמיהן", "מקודשת"]
def paragraph4 : List String := ["גמ׳", "בערלה", "מנלן", "דתניא", "(ויקרא", "יט,", "כג)", "ערלים", "לא", "יאכל", "אין", "לי", "אלא", "איסור", "אכילה", "הנאה", "מנין", "שלא", "יהנה", "ממנו", "ולא", "יצבע", "בו", "ולא", "ידליק", "בו", "את", "הנר", "ת\"ל", "(ויקרא", "יט,", "כג)", "וערלתם", "(את)", "ערלתו", "לרבות", "את", "כולם"]
def paragraph9 : List String := ["ממאי", "דהאי", "לא", "יאכל", "את", "בשרו", "להיכא", "דשחיט", "לאחר", "שנגמר", "דינו", "הוא", "דאתא", "דילמא", "היכא", "דשחיט", "לאחר", "שנגמר", "דינו", "שרי", "והא", "לא", "יאכל", "היכא", "דסקליה", "מיסקל", "הוא", "דאתא", "וכדר'", "אבהו", "א\"ר", "אלעזר"]
def context56bp8 : List String := ["בהנאה", "מנין", "ת\"ל", "(שמות", "כא,", "כח)", "ובעל", "השור", "נקי", "מאי", "משמע", "שמעון", "בן", "זומא", "אומר", "כאדם", "שאומר", "לחבירו", "יצא", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]
def context56bp7 : List String := ["שור", "הנסקל", "מנין", "דתניא", "ממשמע", "שנאמר", "(שמות", "כא,", "כח)", "סקול", "יסקל", "השור", "איני", "יודע", "שנבילה", "היא", "ונבילה", "אסורה", "באכילה", "מה", "ת\"ל", "לא", "יאכל", "את", "בשרו", "מגיד", "לך", "שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"]
def context56bp10 : List String := ["דא\"ר", "אבהו", "א\"ר", "אלעזר", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "ולא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "עד", "שיפרט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבילה"]
def context56bp11 : List String := ["הני", "מילי", "היכא", "דנפקא", "לן", "איסור", "אכילה", "מלא", "יאכל", "הכא", "איסור", "אכילה", "מסקול", "יסקל", "נפקא", "דאי", "ס\"ד", "לאיסור", "הנאה", "הוא", "דכתיב", "נכתוב", "קרא", "לא", "יהנה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph9

def permittedValue (itemBar proceeds : Bool) := !itemBar || proceeds
def broader (benefitBar eating : Bool) := eating || benefitBar
def inference (eatingDerived explicitException : Bool) := eatingDerived && !explicitException

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 93).take 2 = ["אבהו", "א\"ר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 95).take 1 = ["אלעזר"]) else
  if p = «shimon-b-zoma» then decide ((context56bp8.drop 11).take 3 = ["שמעון", "בן", "זומא"]) else
  false

theorem proceeds (b : Bool) :
    ((words.drop 1).take 4 = ["המקדש", "בערלה", "בכלאי", "הכרם"] ∧
     (words.drop 20).take 6 = ["אינה", "מקודשת", "מכרן", "וקידש", "בדמיהן", "מקודשת"]) ∧
    (permittedValue b false ≠ permittedValue b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem nonfoodUse (e : Bool) :
    ((words.drop 36).take 7 = ["אין", "לי", "אלא", "איסור", "אכילה", "הנאה", "מנין"] ∧
     (words.drop 46).take 8 = ["ולא", "יצבע", "בו", "ולא", "ידליק", "בו", "את", "הנר"]) ∧
    (broader true e ≠ broader false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem source (x : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (context56bp7.drop 27).take 7 = ["שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"] ∧
     (context56bp10.drop 13).take 6 = ["אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה"] ∧
     (context56bp11.drop 9).take 6 = ["הכא", "איסור", "אכילה", "מסקול", "יסקל", "נפקא"] ∧
     (words.drop 77).take 7 = ["דילמא", "היכא", "דשחיט", "לאחר", "שנגמר", "דינו", "שרי"] ∧
     (words.drop 84).take 8 = ["והא", "לא", "יאכל", "היכא", "דסקליה", "מיסקל", "הוא", "דאתא"]) ∧
    (inference true x ≠ inference false x ↔ x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ForbiddenBenefitAndTheOx
