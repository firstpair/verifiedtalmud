import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:1, 24a:4–5, 24a:20. Contrast a common pair of obligations with separate families following the required releases. In the latter each survivor may have encountered his own widow. This tests possibility only. For an otherwise eligible brother record priority and effective performance separately. A younger brother who has acted lacks priority but succeeds. Following the comparison over the page, take only property already held by the deceased. Additional expected property cannot enlarge this share. -/
namespace Talmud.EldestPriorityAndFutureProperty
open Catalog

def paragraph1 : List String := ["התם", "אי", "למ\"ד", "יש", "זיקה", "יש", "זיקה", "ואי", "למ\"ד", "אסור", "לבטל", "מצות", "יבמין", "אסור", "לבטל", "מצות", "יבמין", "הכא", "כל", "חד", "וחד", "אימור", "דידיה", "קא", "מתרמיא", "ליה:"]
def paragraph4 : List String := ["מתני׳", "מצוה", "בגדול", "לייבם", "ואם", "קדם", "הקטן", "זכה:"]
def paragraph5 : List String := ["גמ׳", "ת\"ר", "(דברים", "כה,", "ו)", "והיה", "הבכור", "מיכן", "שמצוה", "בגדול", "לייבם", "(דברים", "כה,", "ו)", "אשר", "תלד", "פרט", "לאילונית", "שאין", "יולדת", "יקום", "על", "שם", "אחיו", "לנחלה"]
def paragraph20 : List String := ["ואלא", "בכור", "דקרייה", "רחמנא"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph20
def context23bp14 : List String := ["מ\"ש", "מהא", "דתנן", "ארבעה", "אחין", "שנים", "מהן", "נשואין", "שתי", "אחיות", "ומתו", "הנשואין", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות"]
def context24ap17 : List String := ["ואימא", "כי", "איכא", "בכור", "ליהדר", "אגדול", "כי", "ליכא", "בכור", "אין", "חוזרין", "אצל", "גדול", "אלמה", "תני", "אביי", "קשישא", "מצוה", "בגדול", "לייבם", "לא", "רצה", "הולכים", "אצל", "אחיו", "הקטן", "לא", "רצה", "חוזרין", "אצל", "גדול"]
def context24bp1 : List String := ["למאי", "הלכתא", "לגריעותא", "מה", "בכור", "אינו", "נוטל", "בראוי", "כבמוחזק", "אף", "האי", "אינו", "נוטל", "בראוי", "כבמוחזק:"]
def possible (sameHouse oneOwn : Bool) := !sameHouse && oneOwn
def unionStatus (eldest acted : Bool) := (eldest,acted)
def inherited (held _expected : Nat) := held
def inPassage (p : Person) : Bool :=
  if p = «abaye-the-elder» then decide ((context24ap17.drop 13).take 4 = ["אלמה", "תני", "אביי", "קשישא"]) else
  false

theorem uncertainMatch  :
    ((words.drop 18).take 8 = ["כל", "חד", "וחד", "אימור", "דידיה", "קא", "מתרמיא", "ליה:"]) ∧
    (((context23bp14.drop 8).take 6 = ["שתי", "אחיות", "ומתו", "הנשואין", "את", "האחיות"]) ∧ (possible false true = true ∧ possible true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem younger  :
    (inPassage «abaye-the-elder» = true ∧
     (words.drop 30).take 4 = ["ואם", "קדם", "הקטן", "זכה:"] ∧
     (words.drop 41).take 4 = ["מיכן", "שמצוה", "בגדול", "לייבם"]) ∧
    (unionStatus false true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem heldProperty (present expected extra : Nat) :
    ((words.drop 59).take 4 = ["ואלא", "בכור", "דקרייה", "רחמנא"]) ∧
    (((context24bp1.drop 11).take 4 = ["אינו", "נוטל", "בראוי", "כבמוחזק:"]) ∧ (inherited present (expected + extra) = inherited present expected)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.EldestPriorityAndFutureProperty
