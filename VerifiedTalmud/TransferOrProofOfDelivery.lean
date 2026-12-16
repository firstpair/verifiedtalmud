import VerifiedTalmud.Catalog
/-! 173a:1–4. The first explanation makes legal transfer itself the issue. Evidence of mere delivery cannot help if delivery is ineffective. The alternative grants effective transfer by delivery. The two views then differ only when proof is missing. -/
namespace Talmud.TransferOrProofOfDelivery
open Catalog

def paragraph1 : List String := ["ואלא", "הא", "דתניא", "כשם", "שאין", "מוציאין", "שטר", "חוב", "זה", "על", "זה", "כך", "אין", "מוציאין", "על", "אחרים", "במאי", "קמיפלגי"]
def paragraph2 : List String := ["באותיות", "נקנות", "במסירה", "קמיפלגי"]
def paragraph3 : List String := ["תנא", "דידן", "סבר", "אותיות", "נקנות", "במסירה", "ותנא", "ברא", "סבר", "אין", "אותיות", "נקנות", "במסירה"]
def paragraph4 : List String := ["ואי", "בעית", "אימא", "דכולי", "עלמא", "אותיות", "נקנות", "במסירה", "והכא", "בצריך", "להביא", "ראיה", "קא", "מיפלגי", "תנא", "דידן", "סבר", "אין", "צריך", "להביא", "ראיה", "ותנא", "ברא", "סבר", "צריך", "להביא", "ראיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev enforce275 (deliveryWorks proofRequired proof : Bool) := deliveryWorks && (!proofRequired || proof)

theorem textualCase (p : Bool) :
    ((words.drop 22).take 13 = ["תנא", "דידן", "סבר", "אותיות", "נקנות", "במסירה", "ותנא", "ברא", "סבר", "אין", "אותיות", "נקנות", "במסירה"]) ∧
    (enforce275 false true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 38).take 11 = ["דכולי", "עלמא", "אותיות", "נקנות", "במסירה", "והכא", "בצריך", "להביא", "ראיה", "קא", "מיפלגי"]) ∧
    (enforce275 true true p ≠ enforce275 true false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TransferOrProofOfDelivery
