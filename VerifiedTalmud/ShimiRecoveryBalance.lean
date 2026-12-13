import VerifiedTalmud.Catalog
/-! 53a:10. Assume the combined recovery equals the loss and there is no overpayment. This arithmetic model does not assign initial shares. Assume full compensation and the applicability of the fallback principle attributed to Rabbi Nathan. -/
namespace Talmud.ShimiRecoveryBalance
open Catalog

def words : List String := ["אמר", "מר", "נפל", "לפניו", "מקול", "הכרייה", "חייב", "ואמאי", "נימא", "כורה", "גרם", "ליה", "אמר", "רב", "שימי", "בר", "אשי", "הא", "מני", "רבי", "נתן", "היא", "דאמר", "בעל", "הבור", "הזיקא", "קא", "עביד", "וכל", "היכא", "דלא", "אפשר", "לאשתלומי", "מהאי", "משתלם", "מהאי"]

def remainderDue (loss recovered : Nat) := loss - recovered

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 14).take 1 = ["שימי"]) else
  false

theorem textualCase (first second loss : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "שימי", "בר", "אשי"] ∧
     (words.drop 30).take 6 = ["דלא", "אפשר", "לאשתלומי", "מהאי", "משתלם", "מהאי"]) ∧
    (first ≤ loss → (first + second = loss ↔ second = remainderDue loss first)) := by
  refine ⟨by decide, ?_⟩
  unfold remainderDue
  omega

theorem consequence (loss first : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 23).take 5 = ["בעל", "הבור", "הזיקא", "קא", "עביד"] ∧
     (words.drop 34).take 2 = ["משתלם", "מהאי"]) ∧
    (0 < loss → (remainderDue loss first = loss ↔ first = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold remainderDue
  omega

end Talmud.ShimiRecoveryBalance
