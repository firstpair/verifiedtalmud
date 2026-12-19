import VerifiedTalmud.Catalog
/-! 75b:8–9. Checks cup. Not reconciled. -/
namespace Talmud.NoOneReconcilesToBlemishes
open Catalog

def paragraph8 : List String := ["א\"ל", "משנתארסה", "משום", "דאיכא", "למימר", "חזקה", "אין", "אדם", "שותה", "בכוס", "אא\"כ", "בודקו", "והאי", "ראה", "וניפייס", "הוא"]
def paragraph9 : List String := ["אי", "הכי", "עד", "שלא", "תתארס", "נמי", "אלא", "אמרינן", "חזקה", "אין", "אדם", "מיפייס", "במומין", "הכא", "נמי", "חזקה", "אין", "אדם", "מיפייס", "במומין"]

def words : List String := paragraph8 ++ paragraph9
abbrev reconciles4854 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 7 = ["חזקה", "אין", "אדם", "שותה", "בכוס", "אא\"כ", "בודקו"]) ∧
    (reconciles4854 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["חזקה", "אין", "אדם", "מיפייס", "במומין"]) ∧
    (reconciles4854 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOneReconcilesToBlemishes
