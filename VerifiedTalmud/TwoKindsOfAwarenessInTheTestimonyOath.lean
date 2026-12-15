import VerifiedTalmud.Catalog
/-! 30a:3. Assume the witness knowingly denies remembered testimony. The second argument tracks awareness of liability for the oath. The aligned explanation distinguishes forgetting the evidence from ignorance about the offering. Compare denials with those two awareness flags interchanged. -/
namespace Talmud.TwoKindsOfAwarenessInTheTestimonyOath
open Catalog

def words : List String := ["וחייבין", "על", "זדון", "השבועה", "ועל", "שגגתה", "עם", "זדון", "העדות", "ואינן", "חייבין", "על", "שגגתה", "ומה", "הן", "חייבין", "על", "זדון", "השבועה", "קרבן", "עולה", "ויורד:"]

abbrev liable (knowsTestimony _knowsLiability : Bool) := knowsTestimony

theorem textualCase (k : Bool) :
    ((words.drop 4).take 5 = ["ועל", "שגגתה", "עם", "זדון", "העדות"]) ∧
    (liable true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (t l : Bool) :
    ((words.drop 9).take 4 = ["ואינן", "חייבין", "על", "שגגתה"]) ∧
    ((liable t l ≠ liable l t) ↔ t ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.TwoKindsOfAwarenessInTheTestimonyOath
