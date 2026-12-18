import VerifiedTalmud.Catalog
/-! 32b:8–9. Ḥanin transmits Ḥanina’s praise with Moses as the example. Ḥiyya bar Abba transmits Yoḥanan’s warning. Follow the aligned reading of examining a prayer as expecting its fulfillment. These predicates classify the two teachings in the reconciliation. They make no empirical prediction about prayer. -/
namespace Talmud.PrayerLengthAndExpectation
open Catalog

def paragraph8 : List String := ["א\"ר", "חנין", "א\"ר", "חנינא", "כל", "המאריך", "בתפלתו", "אין", "תפלתו", "חוזרת", "ריקם", "מנא", "לן", "ממשה", "רבינו", "שנא'", "(דברים", "ט,", "כו)", "ואתפלל", "אל", "ה'", "וכתיב", "בתריה", "וישמע", "ה'", "אלי", "גם", "בפעם", "ההיא"]
def paragraph9 : List String := ["איני", "והא", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "המאריך", "בתפלתו", "ומעיין", "בה", "סוף", "בא", "לידי", "כאב", "לב", "שנא'", "(משלי", "יג,", "יב)", "תוחלת", "ממושכה", "מחלה", "לב", "מאי", "תקנתיה", "יעסוק", "בתורה", "שנא'", "(משלי", "יג,", "יב)", "ועץ", "חיים", "תאוה", "באה", "ואין", "עץ", "חיים", "אלא", "תורה", "שנאמר", "(משלי", "ג,", "יח)", "עץ", "חיים", "היא", "למחזיקים", "בה", "לא", "קשיא", "הא", "דמאריך", "ומעיין", "בה", "הא", "דמאריך", "ולא", "מעיין", "בה"]

def words : List String := paragraph8 ++ paragraph9
abbrev praise1257 (long expects : Bool) := long && !expects
abbrev pain1257 (long expects : Bool) := long && expects

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 1).take 1 = ["חנין"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 1 = ["חנינא"]) else
  if p = «moses» then decide ((words.drop 13).take 2 = ["ממשה", "רבינו"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 33).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["כל", "המאריך", "בתפלתו", "אין", "תפלתו", "חוזרת", "ריקם"] ∧
     (words.drop 13).take 2 = ["ממשה", "רבינו"] ∧
     (words.drop 38).take 10 = ["כל", "המאריך", "בתפלתו", "ומעיין", "בה", "סוף", "בא", "לידי", "כאב", "לב"]) ∧
    (¬ (praise1257 l e = true ∧ pain1257 l e = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 84).take 9 = ["הא", "דמאריך", "ומעיין", "בה", "הא", "דמאריך", "ולא", "מעיין", "בה"]) ∧
    ((praise1257 true e = true ↔ e = false) ∧ (pain1257 true e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PrayerLengthAndExpectation
