import VerifiedTalmud.Catalog
/-! 43a:1–3, 43a:4–5, 43a:6–7, 43a:10–12, 43a:13. Hold the public carrying risk in Rabba’s decree fixed. The revised explanation distinguishes the first day outside the Temple by its Torah obligation even before the enactment concerning the home. Use the provisional explanation of the two reports. Knowledge of the date permits taking on the first day under this account at either venue. The passage does not yet decide later practice. Represent the two clauses as tests on one participant on the first day. A borrowed or stolen item fails the ownership test. The inauguration occupies the whole day but does not recur for future generations. Taking the branch has the reverse pair of features. Give the repeated verb for dwelling priority, selecting the inauguration and its nights. Without it the analogies depend on which feature is preferred. -/
namespace Talmud.TheDecreeAndTheSukkahNights
open Catalog

def paragraph1 : List String := ["ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים", "והיינו", "טעמא", "דשופר", "והיינו", "טעמא", "דמגילה"]
def paragraph2 : List String := ["אי", "הכי", "יום", "ראשון", "נמי", "ראשון", "הא", "תקינו", "ליה", "רבנן", "בביתו", "התינח", "אחר", "תקנה", "קודם", "תקנה", "מאי", "איכא", "למימר"]
def paragraph3 : List String := ["אלא", "ראשון", "דאיתיה", "מן", "התורה", "בגבולין", "לא", "גזרו", "בהו", "רבנן", "הנך", "דליתנהו", "מן", "התורה", "בגבולין", "גזרו", "בהו", "רבנן"]
def paragraph4 : List String := ["אי", "הכי", "האידנא", "נמי", "אנן", "לא", "ידעינן", "בקיבועא", "דירחא", "אינהו", "דידעי", "בקיבועא", "דירחא", "לידחו"]
def paragraph5 : List String := ["אין", "הכי", "נמי", "(דתני)", "חדא", "ביום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת", "כל", "העם", "מוליכין", "את", "לולביהן", "להר", "הבית", "(ותניא)", "אידך", "לבית", "הכנסת", "שמע", "מינה", "כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים", "שמע", "מינה"]
def paragraph6 : List String := ["דאיתיה", "מן", "התורה", "בגבולין", "מנא", "לן", "דתניא", "(ויקרא", "כג,", "מ)", "ולקחתם", "שתהא", "לקיחה", "ביד", "כל", "אחד", "ואחד"]
def paragraph7 : List String := ["לכם", "משלכם", "להוציא", "את", "השאול", "ואת", "הגזול", "ביום", "ואפילו", "בשבת", "ראשון", "אפי'", "בגבולין", "הראשון", "מלמד", "שאינו", "דוחה", "אלא", "יום", "טוב", "הראשון", "בלבד"]
def paragraph10 : List String := ["וסוכה", "גופה", "מנלן", "דת\"ר", "(ויקרא", "כג,", "מב)", "בסוכות", "תשבו", "שבעת", "ימים", "ימים", "ואפי'", "לילות", "אתה", "אומר", "ימים", "ואפי'", "לילות", "או", "אינו", "אלא", "ימים", "ולא", "לילות", "ודין", "הוא", "נאמר", "כאן", "ימים", "ונאמר", "בלולב", "ימים", "מה", "להלן", "ימים", "ולא", "לילות", "אף", "כאן", "ימים", "ולא", "לילות"]
def paragraph11 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "כאן", "ימים", "ונאמר", "במלואים", "ימים", "מה", "להלן", "ימים", "ואפילו", "לילות", "אף", "כאן", "ימים", "ואפי'", "לילות"]
def paragraph12 : List String := ["נראה", "למי", "דומה", "דנין", "דבר", "שמצותו", "כל", "היום", "מדבר", "שמצותו", "כל", "היום", "ואל", "יוכיח", "דבר", "שמצותו", "שעה", "אחת", "או", "כלך", "לדרך", "זו", "דנין", "דבר", "שמצותו", "לדורות", "מדבר", "שמצותו", "לדורות", "ואל", "יוכיחו", "מלואים", "שאין", "נוהגין", "לדורות"]
def paragraph13 : List String := ["ת\"ל"]
def context42bp10 : List String := ["גמ׳", "אמאי", "טלטול", "בעלמא", "הוא", "ולידחי", "שבת", "אמר", "רבה", "גזרה", "שמא", "יטלנו", "בידו", "וילך", "אצל", "בקי", "ללמוד"]
def context43bp1 : List String := ["תשבו", "תשבו", "לגזרה", "שוה", "נאמר", "כאן", "תשבו", "ונאמר", "במלואים", "(ויקרא", "ח,", "לה)", "תשבו", "מה", "להלן", "ימים", "ואפי'", "לילות", "אף", "כאן", "ימים", "ואפילו", "לילות:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def takeOnSabbath (biblical knownDate : Bool) := biblical && knownDate
def acquired (taken owned : Bool) := taken && owned
def similar (allDay generations : Bool) (preferTime : Bool) :=
  if preferTime then allDay else generations
def coversNight (sharedVerb preferTime : Bool) :=
  sharedVerb || similar true false preferTime

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context42bp10.drop 7).take 2 = ["אמר", "רבה"]) else
  false

theorem earlierPractice (first atHome : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים"] ∧
     (words.drop 25).take 5 = ["קודם", "תקנה", "מאי", "איכא", "למימר"] ∧
     (words.drop 31).take 5 = ["ראשון", "דאיתיה", "מן", "התורה", "בגבולין"]) ∧
    (takeOnSabbath first true = first ∧ (first && atHome) ≠ first ↔ first = true ∧ atHome = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases atHome <;> decide

theorem differentVenues (known temple : Bool) :
    ((words.drop 57).take 5 = ["אינהו", "דידעי", "בקיבועא", "דירחא", "לידחו"] ∧
     (words.drop 88).take 11 = ["כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]) ∧
    (((takeOnSabbath true known && temple) || (takeOnSabbath true known && !temple)) = known) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases temple <;> decide

theorem takingOnesOwn (takes owns : Bool) :
    ((words.drop 112).take 6 = ["שתהא", "לקיחה", "ביד", "כל", "אחד", "ואחד"] ∧
     (words.drop 118).take 7 = ["לכם", "משלכם", "להוציא", "את", "השאול", "ואת", "הגזול"]) ∧
    (acquired takes owns = false ↔ takes = false ∨ owns = false) := by
  refine ⟨by decide, ?_⟩
  cases takes <;> cases owns <;> decide

theorem rivalComparisons (t : Bool) :
    ((words.drop 170).take 3 = ["ונאמר", "בלולב", "ימים"] ∧
     (words.drop 190).take 3 = ["ונאמר", "במלואים", "ימים"] ∧
     (words.drop 225).take 4 = ["דנין", "דבר", "שמצותו", "לדורות"]) ∧
    (similar true false t = !(similar false true t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem verbalLink (t : Bool) :
    ((context43bp1.drop 0).take 4 = ["תשבו", "תשבו", "לגזרה", "שוה"] ∧
     (words.drop 238).take 1 = ["ת\"ל"]) ∧
    (coversNight true t = true ∧ coversNight false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheDecreeAndTheSukkahNights
