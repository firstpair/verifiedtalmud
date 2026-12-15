import VerifiedTalmud.Catalog
/-! 27a:1–4. Hold the owner and the eligible priestly recipient fixed. Vary whether the payer is himself a priest. Compare teruma with the gifts singled out for possible confusion. The supposed transfer of sanctity is a mistake. -/
namespace Talmud.PaymentForChoiceOfPriest
open Catalog

def paragraph1 : List String := ["טובת", "הנאה", "לבעלים"]
def paragraph2 : List String := ["כיצד", "ישראל", "שהפריש", "תרומה", "מכריו", "ומצאו", "ישראל", "אחר", "ואמר", "לו", "הא", "לך", "סלע", "זה", "ותנהו", "לבן", "בתי", "כהן", "מותר", "אם", "היה", "כהן", "לכהן", "אסור"]
def paragraph3 : List String := ["ותנא", "מאי", "טעמא", "לא", "קאמר", "מתנות", "כהונה", "אמר", "לך", "תרומה", "דקדושת", "הגוף", "היא", "דכיון", "דלא", "מתחלא", "לא", "אתי", "למיטעי", "בה"]
def paragraph4 : List String := ["הני", "כיון", "דקדושת", "דמים", "נינהו", "אתי", "למיטעי", "בהון", "דבר", "מיתחל", "קדושתייהו", "אארבעה", "זוזי", "ואתא", "למינהג", "בהן", "מנהג", "דחולין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev allowPayment (priestPayer valueGift : Bool) := !priestPayer && !valueGift

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["טובת", "הנאה", "לבעלים"] ∧
     (words.drop 17).take 10 = ["ותנהו", "לבן", "בתי", "כהן", "מותר", "אם", "היה", "כהן", "לכהן", "אסור"]) ∧
    (allowPayment p false = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 36).take 4 = ["תרומה", "דקדושת", "הגוף", "היא"] ∧
     (words.drop 47).take 5 = ["הני", "כיון", "דקדושת", "דמים", "נינהו"] ∧
     (words.drop 60).take 5 = ["ואתא", "למינהג", "בהן", "מנהג", "דחולין"]) ∧
    (allowPayment p false ≠ allowPayment p true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaymentForChoiceOfPriest
