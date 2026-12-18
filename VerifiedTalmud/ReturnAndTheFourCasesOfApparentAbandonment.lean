import VerifiedTalmud.Catalog
/-! 53b:1–4. The comparison with Joshua illustrates the stated return condition. Count the cases covered by these explanations alone, leaving the absence of an explanation undecided. Model the owner’s expectation of continued worship by the taker or via resale. This addresses failure to pursue stolen property and does not by itself explain voluntary departure. -/
namespace Talmud.ReturnAndTheFourCasesOfApparentAbandonment
open Catalog

def paragraph1 : List String := ["אם", "עתידין", "לחזור", "כמלחמת", "יהושע", "אינה", "בטילה"]
def paragraph2 : List String := ["וצריכא", "דאי", "תנא", "לוה", "עליה", "מדלא", "זבנה", "לא", "בטלה", "אבל", "נפלה", "עליה", "מפולת", "מדלא", "קא", "מפני", "לה", "אימא", "בטולי", "בטלה", "צריכא"]
def paragraph3 : List String := ["ואי", "תנא", "נפלה", "עליה", "מפולת", "משום", "דסבר", "הא", "מנחת", "כל", "אימת", "דבעינא", "לה", "שקילנא", "לה", "אבל", "גנבוה", "לסטים", "מדלא", "קא", "מהדר", "אבתרה", "בטולי", "בטלה", "צריכא"]
def paragraph4 : List String := ["ואי", "תנא", "גנבוה", "לסטין", "משום", "דסבר", "אי", "עובד", "כוכבים", "שקיל", "לה", "מפלח", "פלח", "לה", "אי", "ישראל", "שקלה", "איידי", "דדמיה", "יקרין", "מזבין", "לה", "לעובד", "כוכבים", "ופלח", "לה", "אבל", "הניחוה", "הבעלים", "והלכו", "למדינת", "הים", "מדלא", "שקלו", "בהדייהו", "בטולי", "בטלוה", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev reasons1467 (returning : Bool) := ["pledged","recoverable","continued worship"] ++ (if returning then ["overseas"] else [])
abbrev expected1467 (gentile resale : Bool) := gentile || (!gentile && resale)

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 0).take 7 = ["אם", "עתידין", "לחזור", "כמלחמת", "יהושע", "אינה", "בטילה"] ∧
     (words.drop 12).take 4 = ["מדלא", "זבנה", "לא", "בטלה"] ∧
     (words.drop 37).take 6 = ["כל", "אימת", "דבעינא", "לה", "שקילנא", "לה"]) ∧
    ((reasons1467 r).length = 4 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 59).take 20 = ["אי", "עובד", "כוכבים", "שקיל", "לה", "מפלח", "פלח", "לה", "אי", "ישראל", "שקלה", "איידי", "דדמיה", "יקרין", "מזבין", "לה", "לעובד", "כוכבים", "ופלח", "לה"] ∧
     (words.drop 79).take 6 = ["אבל", "הניחוה", "הבעלים", "והלכו", "למדינת", "הים"]) ∧
    ((expected1467 true s = true ∧ expected1467 false s = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReturnAndTheFourCasesOfApparentAbandonment
