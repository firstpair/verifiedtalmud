import VerifiedTalmud.Catalog
/-! 60b:22. The citation concerns exactly one sandal and no foot wound. The choice of foot when there is a wound is a separate question on 61a. Track this prohibition alone. Silence about a pair or bare feet gives no general permission. -/
namespace Talmud.OneSandalWithoutAWound
open Catalog

def words : List String := ["ולא", "ביחיד", "בזמן", "שאין", "ברגלו", "מכה:"]

abbrev barred1723 (left right injured : Bool) := (left != right) && !injured

theorem textualCase (l r w : Bool) :
    ((words.drop 0).take 6 = ["ולא", "ביחיד", "בזמן", "שאין", "ברגלו", "מכה:"]) ∧
    (barred1723 l r w = barred1723 r l w) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> cases w <;> decide

theorem consequence (l r : Bool) :
    ((words.drop 2).take 4 = ["בזמן", "שאין", "ברגלו", "מכה:"]) ∧
    (barred1723 l r false ≠ barred1723 l r true ↔ l ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.OneSandalWithoutAWound
