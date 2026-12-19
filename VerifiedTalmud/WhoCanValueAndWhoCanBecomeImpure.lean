import VerifiedTalmud.Catalog
/-! 61a:9–12. Limit the comparison to the cited teaching. The word man permits a non-Israelite to be valued despite the narrower class able to undertake the valuation. Ḥiyya bar Avin transmits Rabbi Yoḥanan’s ruling from Esau’s inheritance. Honoring parents is absent from the verse. Under the proposed reading only susceptibility to corpse impurity supplies the intended exclusion. -/
namespace Talmud.WhoCanValueAndWhoCanBecomeImpure
open Catalog

def paragraph9 : List String := ["אמר", "מר", "דבר", "אל", "בני", "ישראל", "ולא", "לעובדי", "כוכבים", "וכל", "היכא", "דכתיב", "ישראל", "עובדי", "כוכבים", "לא", "והא", "גבי", "ערכין", "דכתיב", "(ויקרא", "כז,", "ב)", "דבר", "אל", "בני", "ישראל", "ותניא", "בני", "ישראל", "מעריכין", "ואין", "העובדי", "כוכבים", "מעריכין"]
def paragraph10 : List String := ["יכול", "לא", "יהו", "נערכין", "ת\"ל", "איש"]
def paragraph11 : List String := ["שאני", "הכא", "דאמר", "קרא", "(במדבר", "ו,", "ז)", "לאביו", "ולאמו", "לא", "יטמא", "במי", "שיש", "לו", "אב", "יצא", "עובד", "כוכבים", "שאין", "לו", "אב", "למאי", "אילימא", "לענין", "ירושה", "והא\"ר", "חייא", "בר", "אבין", "א\"ר", "יוחנן", "עובד", "כוכבים", "יורש", "את", "אביו", "דבר", "תורה", "שנאמר", "(דברים", "ב,", "ה)", "כי", "ירושה", "לעשו", "נתתי", "את", "הר", "שעיר"]
def paragraph12 : List String := ["אלא", "במי", "שמוזהר", "על", "כיבוד", "אביו", "מי", "כתיב", "כבד", "אביך", "גבי", "נזיר", "אלא", "אמר", "קרא", "לאביו", "ולאמו", "לא", "יטמא", "במי", "שיש", "לו", "טומאה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context61ap11 : List String := ["שאני", "הכא", "דאמר", "קרא", "(במדבר", "ו,", "ז)", "לאביו", "ולאמו", "לא", "יטמא", "במי", "שיש", "לו", "אב", "יצא", "עובד", "כוכבים", "שאין", "לו", "אב", "למאי", "אילימא", "לענין", "ירושה", "והא\"ר", "חייא", "בר", "אבין", "א\"ר", "יוחנן", "עובד", "כוכבים", "יורש", "את", "אביו", "דבר", "תורה", "שנאמר", "(דברים", "ב,", "ה)", "כי", "ירושה", "לעשו", "נתתי", "את", "הר", "שעיר"]
def context61bp1 : List String := ["יצא", "עובד", "כוכבים", "שאין", "לו", "טומאה", "מנלן", "דלית", "להו", "טומאה", "דאמר", "קרא", "(במדבר", "יט,", "כ)", "ואיש", "אשר", "יטמא", "ולא", "יתחטא", "ונכרתה", "הנפש", "ההיא", "מתוך", "הקהל", "במי", "שיש", "לו", "קהל", "יצא", "זה", "שאין", "לו", "קהל"]
def valuation (israel speaker : Bool) := israel || !speaker
def fits (inheritanceCriterion inheritance impurity : Bool) :=
  if inheritanceCriterion then inheritance else impurity
def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((context61ap11.drop 26).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context61ap11.drop 29).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «esau» then decide ((context61ap11.drop 44).take 1 = ["לעשו"]) else
  false

theorem textualCase (israel : Bool) :
    ((words.drop 2).take 7 = ["דבר", "אל", "בני", "ישראל", "ולא", "לעובדי", "כוכבים"] ∧
     (words.drop 28).take 7 = ["בני", "ישראל", "מעריכין", "ואין", "העובדי", "כוכבים", "מעריכין"] ∧
     (words.drop 35).take 6 = ["יכול", "לא", "יהו", "נערכין", "ת\"ל", "איש"]) ∧
    (valuation israel false ≠ valuation israel true ↔ israel = false) := by
  refine ⟨by decide, ?_⟩
  cases israel <;> decide

theorem consequence (useInheritance : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «esau» = true ∧
     (words.drop 48).take 4 = ["לאביו", "ולאמו", "לא", "יטמא"] ∧
     (words.drop 72).take 7 = ["עובד", "כוכבים", "יורש", "את", "אביו", "דבר", "תורה"] ∧
     (words.drop 83).take 7 = ["כי", "ירושה", "לעשו", "נתתי", "את", "הר", "שעיר"] ∧
     (words.drop 96).take 6 = ["מי", "כתיב", "כבד", "אביך", "גבי", "נזיר"] ∧
     (words.drop 109).take 4 = ["במי", "שיש", "לו", "טומאה"]) ∧
    (((context61bp1.drop 0).take 6 = ["יצא", "עובד", "כוכבים", "שאין", "לו", "טומאה"]) ∧ (fits useInheritance true false = false ↔ useInheritance = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases useInheritance <;> decide

end Talmud.WhoCanValueAndWhoCanBecomeImpure
