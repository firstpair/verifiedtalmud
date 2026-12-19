import VerifiedTalmud.Catalog
/-! 52b:12. On Rava’s interpretation the inner altar is insufficient because the curtain is also required. The status of the remainder does not supply a missing curtain application. Compare the proposal in the preceding question with Rava’s alternative. They differ only once both inner components are present and the remainder alone is absent. -/
namespace Talmud.CompletingTheInnerBloodService
open Catalog

def words : List String := ["אלא", "אין", "מזבח", "הפנימי", "ממרקן", "בלבד", "אלא", "פרוכת"]

def context52bp10 : List String := ["א\"ל", "רבא", "אי", "הכי", "תיתי", "בק\"ו"]
def context52bp9 : List String := ["מאי", "שאין", "מזבח", "הפנימי", "ממרקן", "לאו", "אלו", "שיריים"]
def context52bp11 : List String := ["מה", "שיריים", "הפנימיים", "שסופן", "חובה", "בחוץ", "עשאן", "בתחלה", "בחוץ", "לא", "כיפר", "הניתנין", "למעלה", "שאין", "סופן", "חובה", "למטה", "ועשאן", "בתחלה", "למטה", "אינו", "דין", "שלא", "כיפר"]
def complete (requireRemainder altar curtain remainder : Bool) :=
  altar && curtain && (!requireRemainder || remainder)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context52bp10.drop 0).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["אין", "מזבח", "הפנימי", "ממרקן", "בלבד", "אלא", "פרוכת"]) ∧
    (complete false true c r = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (a c r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["אין", "מזבח", "הפנימי", "ממרקן", "בלבד"]) ∧
    (((context52bp9.drop 0).take 8 = ["מאי", "שאין", "מזבח", "הפנימי", "ממרקן", "לאו", "אלו", "שיריים"] ∧ (context52bp11.drop 0).take 11 = ["מה", "שיריים", "הפנימיים", "שסופן", "חובה", "בחוץ", "עשאן", "בתחלה", "בחוץ", "לא", "כיפר"]) ∧ (complete true a c r ≠ complete false a c r ↔ a = true ∧ c = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> cases r <;> decide

end Talmud.CompletingTheInnerBloodService
