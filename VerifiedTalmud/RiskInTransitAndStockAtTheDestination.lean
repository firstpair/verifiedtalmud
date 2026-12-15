import VerifiedTalmud.Catalog
/-! 73a:1–2. Use complementary flags for the two exclusive assignments of risk. Keep local stock independent of the risk assignment in the preceding case. -/
namespace Talmud.RiskInTransitAndStockAtTheDestination
open Catalog

def paragraph1 : List String := ["ברשות", "מוכר", "מותר", "ברשות", "לוקח", "אסור"]
def paragraph2 : List String := ["המוליך", "פירות", "ממקום", "למקום", "מצאו", "חבירו", "ואמר", "לו", "תנם", "לי", "ואני", "אעלה", "לך", "פירות", "שיש", "לי", "באותו", "מקום", "אם", "יש", "לו", "פירות", "באותו", "מקום", "מותר", "ואם", "לאו", "אסור", "והחמרין", "מעלים", "במקום", "היוקר", "כבמקום", "הזול", "ואינן", "חוששין"]

def words : List String := paragraph1 ++ paragraph2
abbrev packageAllowed (sellerRisk : Bool) := sellerRisk
abbrev produceAllowed (stockThere : Bool) := stockThere

theorem textualCase (r : Bool) :
    ((words.drop 0).take 6 = ["ברשות", "מוכר", "מותר", "ברשות", "לוקח", "אסור"]) ∧
    (packageAllowed r ≠ packageAllowed (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r s : Bool) :
    ((words.drop 24).take 10 = ["אם", "יש", "לו", "פירות", "באותו", "מקום", "מותר", "ואם", "לאו", "אסור"]) ∧
    (packageAllowed r ≠ produceAllowed s ↔ r ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.RiskInTransitAndStockAtTheDestination
