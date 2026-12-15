import VerifiedTalmud.Catalog
/-! 90a:1–2. Follow the first account of the dispute and distinguish consensus on liability from consensus on exemption. Treat disagreement as its own result without assigning either side’s verdict. -/
namespace Talmud.ScopeOfTheDisputeOverPartialCancellation
open Catalog

def paragraph1 : List String := ["מחלוקת", "בעוקר", "הגוף", "דעבודת", "כוכבים", "וקיום", "מקצת", "וביטול", "מקצת", "דעבודת", "כוכבים", "דרחמנא", "אמר", "(דברים", "יג,", "ו)", "מן", "הדרך", "אפילו", "מקצת", "הדרך"]
def paragraph2 : List String := ["אבל", "עוקר", "הגוף", "דשאר", "מצות", "דברי", "הכל", "בחנק", "וקיום", "מקצת", "וביטול", "מקצת", "דבשאר", "מצות", "דברי", "הכל", "פטור"]

def words : List String := paragraph1 ++ paragraph2
inductive Reading where | disputed | agreedLiability | agreedExemption deriving DecidableEq
def status (idolatry partialOnly : Bool) : Reading := if idolatry then .disputed else if partialOnly then .agreedExemption else .agreedLiability

theorem textualCase (i : Bool) :
    ((words.drop 18).take 3 = ["אפילו", "מקצת", "הדרך"] ∧
     (words.drop 21).take 7 = ["אבל", "עוקר", "הגוף", "דשאר", "מצות", "דברי", "הכל"]) ∧
    (status i true ≠ status i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i p : Bool) :
    ((words.drop 29).take 9 = ["וקיום", "מקצת", "וביטול", "מקצת", "דבשאר", "מצות", "דברי", "הכל", "פטור"]) ∧
    (status i p = .agreedExemption ↔ i = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ScopeOfTheDisputeOverPartialCancellation
