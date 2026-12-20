import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoDirectionsOfTerumaEligibility
/-! 69a:8–9, 69a:10–11, 69a:14, 69a:19. The first test looks for exclusion from the beginning. Treat the separate textual comparison involving the offspring as an additional ground for the second case. Take the High Priest and widow analogy as requiring the act and rejecting the additional need for betrothal. Apply the preceding comparison to the second-generation Egyptian convert. In the example the union is prohibited while the next generation is eligible, so Rabbi Yosei’s extra condition is decisive. For the Israelite woman and a priest in the continuation, assume the union alone grants no entitlement. Contrast pregnancy with the birth of a child who can confer it, holding other disqualifications absent. -/
namespace Talmud.WhichFeatureOfThePrecedentMatters
open Catalog

def paragraph8 : List String := ["ואימא", "נבעלה", "לפסול", "לה", "אף", "מחזיר", "גרושתו", "לאיש", "זר", "אמר", "רחמנא", "מי", "שזר", "אצלה", "מעיקרא", "לאפוקי", "האי", "דלא", "זר", "אצלה", "מעיקרא", "הוא"]
def paragraph9 : List String := ["אי", "הכי", "חלל", "דלאו", "זר", "הוא", "מעיקרא", "לא", "לפסול", "אמר", "קרא", "(ויקרא", "כא,", "טו)", "לא", "יחלל", "זרעו", "בעמיו", "מקיש", "זרעו", "לו", "מה", "הוא", "פוסל", "אף", "זרעו", "נמי", "פוסל"]
def paragraph10 : List String := ["ואימא", "משעת", "הויה", "דומיא", "דכהן", "גדול", "באלמנה", "מה", "כהן", "גדול", "באלמנה", "בביאה", "אף", "האי", "נמי", "בביאה"]
def paragraph11 : List String := ["ואימא", "עד", "דאיכא", "הויה", "וביאה", "דומיא", "דכ\"ג", "באלמנה", "מה", "כהן", "גדול", "באלמנה", "בביאה", "לחודה", "אף", "האי", "נמי", "בביאה", "לחודה"]
def paragraph14 : List String := ["ושניהם", "לא", "למדוה", "אלא", "מכהן", "גדול", "באלמנה", "ת\"ק", "סבר", "מה", "כ\"ג", "באלמנה", "שביאתו", "בעבירה", "ופוסל", "אף", "האי", "נמי", "פוסל"]
def paragraph19 : List String := ["מתני׳", "האונס", "והמפתה", "והשוטה", "לא", "פוסלין", "ולא", "מאכילין", "ואם", "אינן", "ראויין", "לבא", "בישראל", "הרי", "אלו", "פוסלין", "כיצד", "(היה)", "ישראל", "שבא", "על", "בת", "כהן", "תאכל", "בתרומה"]
def context69ap13 : List String := ["אמר", "ר'", "יוחנן", "מצרי", "שני", "ואדומי", "שני", "איכא", "בינייהו"]
def context69ap12 : List String := ["ורבי", "יוסי", "אומר", "כל", "שזרעו", "פסול", "פוסל", "וכל", "שאין", "זרעו", "פסול", "אינו", "פוסל", "מאי", "איכא", "בין", "ת\"ק", "לרבי", "יוסי"]
def context69ap15 : List String := ["ורבי", "יוסי", "סבר", "ככהן", "גדול", "מה", "כהן", "גדול", "שזרעו", "פסול", "ופוסל", "אף", "כל", "שזרעו", "פסול", "פוסל", "לאפוקי", "מצרי", "שני", "דאין", "זרעו", "פסול", "דכתיב", "(דברים", "כג,", "ט)", "בנים", "אשר", "יולדו", "להם", "דור", "שלישי", "יבא", "להם", "בקהל", "ה':"]
def context69bp1 : List String := ["עיברה", "לא", "תאכל", "בתרומה", "נחתך", "העובר", "במעיה", "תאכל", "היה", "כהן", "שבא", "על", "בת", "ישראל", "לא", "תאכל", "בתרומה", "עיברה", "לא", "תאכל", "ילדה", "תאכל", "נמצא", "כחו", "של", "בן", "גדול", "משל", "אב"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph14 ++ paragraph19

def initialTest (original special : Bool) := original || special
def completeTest (union contract requireBoth : Bool) := union && (!requireBoth || contract)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context69ap13.drop 2).take 3 = ["יוחנן", "מצרי", "שני"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context69ap12.drop 1).take 2 = ["יוסי", "אומר"]) else
  false

theorem laterRestriction (o s : Bool) :
    ((words.drop 15).take 7 = ["לאפוקי", "האי", "דלא", "זר", "אצלה", "מעיקרא", "הוא"] ∧
     (words.drop 40).take 3 = ["מקיש", "זרעו", "לו"]) ∧
    (initialTest o s ≠ o ↔ o = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem contractAndAct (a c : Bool) :
    ((words.drop 53).take 4 = ["דומיא", "דכהן", "גדול", "באלמנה"] ∧
     (words.drop 80).take 5 = ["אף", "האי", "נמי", "בביאה", "לחודה"]) ∧
    (completeTest a c false ≠ completeTest a c true ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem theSecondGeneration (child : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context69ap15.drop 16).take 6 = ["לאפוקי", "מצרי", "שני", "דאין", "זרעו", "פסול"] ∧
     (words.drop 94).take 6 = ["מה", "כ\"ג", "באלמנה", "שביאתו", "בעבירה", "ופוסל"]) ∧
    (TwoDirectionsOfTerumaEligibility.exclusion true child true ≠ TwoDirectionsOfTerumaEligibility.exclusion true child false ↔ child = false) := by
  refine ⟨by decide, ?_⟩
  cases child <;> decide

theorem greaterEffectOfAChild (born priestChild : Bool) :
    ((context69bp1.drop 20).take 9 = ["ילדה", "תאכל", "נמצא", "כחו", "של", "בן", "גדול", "משל", "אב"] ∧
     (words.drop 108).take 4 = ["לא", "פוסלין", "ולא", "מאכילין"]) ∧
    ((born && priestChild) ≠ false ↔ born = true ∧ priestChild = true) := by
  refine ⟨by decide, ?_⟩
  cases born <;> cases priestChild <;> decide

end Talmud.WhichFeatureOfThePrecedentMatters
