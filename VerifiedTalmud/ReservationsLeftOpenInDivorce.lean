import VerifiedTalmud.Catalog
/-! 85a:13–26. Rava questions Rav Naḥman. Treat expected birth and the relative frequency of death as distinct grounds for resisting the analogy. The two replies each need their own premise. The fathers example could refer to a forbidden marriage. Contrast two possible tests while other routes to marriage remain open. One counts only access to marriage, the other also counts relations, incidents of marriage and every mode of betrothal. The text leaves the questions open. -/
namespace Talmud.ReservationsLeftOpenInDivorce
open Catalog

def paragraph13 : List String := ["חוץ", "מן", "הנולדים", "מהו", "השתא", "מיהא", "לא", "איתיליד", "או", "דלמא", "עתידי", "דמתיילדי"]
def paragraph14 : List String := ["א\"ל", "תניתוה", "לעבד", "ולעובד", "כוכבים", "אם", "איתא", "עבד", "ועובד", "כוכבים", "נמי", "עבידי", "דמיגיירי"]
def paragraph15 : List String := ["הנך", "לאו", "לאיגיורי", "קיימי", "הני", "לאיתילודי", "קיימי"]
def paragraph16 : List String := ["חוץ", "מבעל", "אחותה", "מהו", "השתא", "מיהא", "לא", "חזיא", "ליה", "או", "דלמא", "זמנין", "דמתה", "אחותה", "וחזיא", "ליה"]
def paragraph17 : List String := ["אמר", "ליה", "תניתוה", "לעבד", "ולעובד", "כוכבים", "עבד", "ועובד", "כוכבים", "נמי", "עבידי", "דמיגיירי", "גירות", "לא", "שכיחא", "מיתה", "שכיחא"]
def paragraph18 : List String := ["חוץ", "מזנותיך", "מהו", "בנשואין", "הא", "לא", "שייר", "או", "דלמא", "שייר", "בביאה"]
def paragraph19 : List String := ["א\"ל", "תניתוה", "לאבא", "ולאביך", "ובמאי", "אילימא", "בנשואין", "אבא", "ואביך", "בני", "נשואין", "נינהו", "אלא", "לאו", "בזנות", "ולאבא", "ולאביך", "הוא", "דלא", "שייר", "הא", "לאחר", "שייר"]
def paragraph20 : List String := ["דלמא", "בנשואין", "דעבר", "ואינסיב"]
def paragraph21 : List String := ["חוץ", "משלא", "כדרכה", "מהו", "בכדרכה", "הא", "לא", "שייר", "או", "דלמא", "(ויקרא", "כ,", "יג)", "משכבי", "אשה", "כתיב"]
def paragraph22 : List String := ["חוץ", "מהפרת", "נדריך", "מהו", "בנשואין", "הא", "לא", "שייר", "או", "דלמא", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפירנו", "כתיב"]
def paragraph23 : List String := ["חוץ", "מתרומתיך", "מהו", "בנשואין", "הא", "לא", "שייר", "או", "דלמא", "(ויקרא", "כב,", "יא)", "קנין", "כספו", "כתיב"]
def paragraph24 : List String := ["חוץ", "מירושתיך", "מהו", "בנשואין", "הא", "לא", "שייר", "או", "דלמא", "(במדבר", "כז,", "יא)", "לשארו", "וירש", "אותה", "כתיב"]
def paragraph25 : List String := ["חוץ", "מקידושיך", "בשטר", "מהו", "מי", "אמרינן", "אפשר", "דמקדש", "לה", "בכסף", "ובביאה", "או", "דלמא", "ויצאה", "והיתה", "איתקוש", "הוויות", "להדדי"]
def paragraph26 : List String := ["תיקו:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26
def context85ap10 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "חוץ", "מקדושי", "קטן", "מהו", "מי", "אמרינן", "השתא", "מיהא", "לאו", "בר", "הויה", "הוא", "או", "דלמא", "אתי", "לכלל", "הויה"]
inductive Future where
  | conversion | birth | deathOfSister
  deriving DecidableEq
inductive Reservation where
  | illicit | atypical | vows | teruma | inheritance | document
  deriving DecidableEq
def distinguish (expected common : Bool) : Future → Bool
  | .conversion => false
  | .birth => expected
  | .deathOfSister => common
def objects (includeRelations includeIncidents equateModes : Bool) : Reservation → Bool
  | .illicit | .atypical => includeRelations
  | .vows | .teruma | .inheritance => includeIncidents
  | .document => equateModes
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context85ap10.drop 0).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context85ap10.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (e c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["חוץ", "מן", "הנולדים", "מהו"] ∧
     (words.drop 13).take 4 = ["תניתוה", "לעבד", "ולעובד", "כוכבים"] ∧
     (words.drop 29).take 3 = ["הני", "לאיתילודי", "קיימי"] ∧
     (words.drop 32).take 4 = ["חוץ", "מבעל", "אחותה", "מהו"] ∧
     (words.drop 60).take 5 = ["גירות", "לא", "שכיחא", "מיתה", "שכיחא"]) ∧
    ((distinguish e c .birth ≠ distinguish e c .conversion ∧ distinguish e c .deathOfSister ≠ distinguish e c .conversion) ↔ e = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem consequence (r : Reservation) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 65).take 3 = ["חוץ", "מזנותיך", "מהו"] ∧
     (words.drop 78).take 2 = ["לאבא", "ולאביך"] ∧
     (words.drop 99).take 4 = ["דלמא", "בנשואין", "דעבר", "ואינסיב"] ∧
     (words.drop 103).take 4 = ["חוץ", "משלא", "כדרכה", "מהו"] ∧
     (words.drop 119).take 4 = ["חוץ", "מהפרת", "נדריך", "מהו"] ∧
     (words.drop 137).take 3 = ["חוץ", "מתרומתיך", "מהו"] ∧
     (words.drop 152).take 3 = ["חוץ", "מירושתיך", "מהו"] ∧
     (words.drop 168).take 4 = ["חוץ", "מקידושיך", "בשטר", "מהו"] ∧
     (words.drop 174).take 5 = ["אפשר", "דמקדש", "לה", "בכסף", "ובביאה"] ∧
     (words.drop 186).take 1 = ["תיקו:"]) ∧
    (objects false false false r = false ∧ objects true true true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReservationsLeftOpenInDivorce
