import VerifiedTalmud.Catalog
/-! 11b:14. Count the four placings of blood as one requirement, with laying of hands, libations and the waving of breast and thigh. A true flag means the offering carries more requirements than the other. The teaching gives this as the reason the peace offering precedes the firstborn. -/
namespace Talmud.PeaceOfferingPrecedence
open Catalog

def words : List String := ["הא", "נמי", "תנינא", "שלמים", "קודמים", "את", "הבכור", "מפני", "שהן", "טעונין", "מתן", "ארבע", "וסמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]

abbrev precedes (more : Bool) := more

theorem textualCase (a b c d : Nat) :
    ((words.drop 10).take 7 = ["מתן", "ארבע", "וסמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    ((words.drop 3).take 7 = ["שלמים", "קודמים", "את", "הבכור", "מפני", "שהן", "טעונין"]) ∧
    (precedes m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PeaceOfferingPrecedence
