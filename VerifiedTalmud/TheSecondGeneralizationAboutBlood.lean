import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:3–9. Explicit mention prevents restricting birds by the animal’s nest-law distinction. The second generality concerns excision while the first concerns a prohibition. The school of Rabbi Yishmael permits the combined reading despite this mismatch. Compare its reach with the closed-list alternative. On Rav Adda bar Avin’s reading at 21a:10 treat the koy as a distinct kind outside the literal list. Test the complete resemblance profile of light and severe impurity, permitted and prohibited states, and flesh. -/
namespace Talmud.TheSecondGeneralizationAboutBlood
open Catalog

def paragraph3 : List String := ["אי", "מה", "בהמה", "שאינה", "באם", "על", "הבנים", "אף", "עוף", "שאינו", "באם", "על", "הבנים", "תלמוד", "לומר", "לעוף", "ולבהמה"]
def paragraph4 : List String := ["ואימא", "כל", "דם", "כלל", "עוף", "ובהמה", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "עוף", "ובהמה", "אין", "מידי", "אחרינא", "לא"]
def paragraph5 : List String := ["(ויקרא", "ז,", "כז)", "נפש", "אשר", "תאכל", "כל", "דם", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def paragraph6 : List String := ["והא", "לא", "דמי", "כללא", "בתרא", "לכללא", "קמא", "כללא", "קמא", "לאו", "כללא", "בתרא", "כרת"]
def paragraph7 : List String := ["האי", "תנא", "דבי", "ר'", "ישמעאל", "כללי", "ופרטי", "דרשינן", "מן", "הדין", "גוונא", "ואף", "על", "גב", "דלא", "דמי", "כללא", "בתרא", "לכללא", "קמא"]
def paragraph8 : List String := ["אמר", "מר", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "שיש", "בו", "טומאה", "קלה", "וטומאה", "חמורה", "ויש", "בה", "איסור", "והיתר", "ויש", "בהן", "מין", "בשר", "אף", "כל", "דבר", "שיש", "בו", "טומאה", "קלה", "וטומאה", "חמורה", "וכו'"]
def paragraph9 : List String := ["אף", "כל", "דקתני", "לאיתויי", "מאי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context21ap7 : List String := ["האי", "תנא", "דבי", "ר'", "ישמעאל", "כללי", "ופרטי", "דרשינן", "מן", "הדין", "גוונא", "ואף", "על", "גב", "דלא", "דמי", "כללא", "בתרא", "לכללא", "קמא"]
def context21ap10 : List String := ["אמר", "רב", "אדא", "בר", "אבין", "לאתויי", "דמו", "של", "כוי", "מאי", "קסבר", "אי", "קסבר", "כוי", "ספיקא", "הוא", "איצטריך", "קרא", "למיסר", "ספיקא", "אלא", "קסבר", "כוי", "בריה", "בפני", "עצמו", "הוא"]
def extended (listed similar acceptsUnlike : Bool) :=
  listed || (similar && acceptsUnlike)
def profileFits (light heavy statusPair flesh : Bool) := light && heavy && statusPair && flesh
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context21ap7.drop 2).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  if p = «rav-adda-b-avin» then decide ((context21ap10.drop 1).take 4 = ["רב", "אדא", "בר", "אבין"]) else
  false

theorem textualCase (listed similar allow : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 7 = ["אי", "מה", "בהמה", "שאינה", "באם", "על", "הבנים"] ∧
     (words.drop 13).take 4 = ["תלמוד", "לומר", "לעוף", "ולבהמה"] ∧
     (words.drop 26).take 5 = ["אין", "בכלל", "אלא", "מה", "שבפרט"] ∧
     (words.drop 45).take 2 = ["חזר", "וכלל"] ∧
     (words.drop 50).take 6 = ["אי", "אתה", "דן", "אלא", "כעין", "הפרט"] ∧
     (words.drop 63).take 6 = ["כללא", "קמא", "לאו", "כללא", "בתרא", "כרת"] ∧
     (words.drop 69).take 5 = ["האי", "תנא", "דבי", "ר'", "ישמעאל"] ∧
     (words.drop 80).take 9 = ["ואף", "על", "גב", "דלא", "דמי", "כללא", "בתרא", "לכללא", "קמא"]) ∧
    (extended true similar allow = true ∧ (extended listed similar true ≠ extended listed similar false ↔ listed = false ∧ similar = true)) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> cases similar <;> cases allow <;> decide

theorem consequence (l h pair flesh : Bool) :
    (inPassage «rav-adda-b-avin» = true ∧
     (words.drop 103).take 15 = ["דבר", "שיש", "בו", "טומאה", "קלה", "וטומאה", "חמורה", "ויש", "בה", "איסור", "והיתר", "ויש", "בהן", "מין", "בשר"] ∧
     (words.drop 128).take 5 = ["אף", "כל", "דקתני", "לאיתויי", "מאי"]) ∧
    (((context21ap10.drop 5).take 4 = ["לאתויי", "דמו", "של", "כוי"] ∧ (context21ap10.drop 22).take 5 = ["כוי", "בריה", "בפני", "עצמו", "הוא"]) ∧ (extended false (profileFits l h pair flesh) true = true ↔ l = true ∧ h = true ∧ pair = true ∧ flesh = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> cases pair <;> cases flesh <;> decide

end Talmud.TheSecondGeneralizationAboutBlood
