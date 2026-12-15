import VerifiedTalmud.Catalog
/-! 13b:19. Use the two appearances and fifty sela category supplied by the aligned explanation. None means the fixed tariff does not apply. Record this inference about the subject of the vow without resolving the later discussion. -/
namespace Talmud.ValuationAndTheOpeningInference
open Catalog

def words : List String := ["גמ׳", "יש", "בערכין", "להקל", "וכו'", "ולהחמיר", "כיצד", "אחד", "שהעריך", "כו':", "בישראל", "אין", "בעובד", "כוכבים", "לא"]

abbrev fixedPayment (israel _attractive : Bool) : Option Nat := if israel then some 50 else none

theorem textualCase (i : Bool) :
    ((words.drop 6).take 4 = ["כיצד", "אחד", "שהעריך", "כו':"] ∧
     (words.drop 10).take 5 = ["בישראל", "אין", "בעובד", "כוכבים", "לא"]) ∧
    (fixedPayment i true = fixedPayment i false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i a : Bool) :
    ((words.drop 10).take 5 = ["בישראל", "אין", "בעובד", "כוכבים", "לא"]) ∧
    (fixedPayment i a = some 50 ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.ValuationAndTheOpeningInference
