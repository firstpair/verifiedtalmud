import VerifiedTalmud.Catalog
/-! 80b:12. In the alternative answer the baraita requires notice only upon total exhaustion. Count remaining units before the new food is supplied. Hold the two kinds fixed. The duty first arises when the last remaining unit is used up. -/
namespace Talmud.WhenTheLastOfTheFoodIsGone
open Catalog

def words : List String := ["ואיבעית", "אימא", "משני", "מינין", "כלה", "שאני:"]

abbrev notify602 (remaining : Nat) := remaining = 0

theorem textualCase (n : Nat) :
    ((words.drop 2).take 4 = ["משני", "מינין", "כלה", "שאני:"]) ∧
    (¬ notify602 n ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold notify602
  omega

theorem consequence (n : Nat) :
    ((words.drop 2).take 4 = ["משני", "מינין", "כלה", "שאני:"]) ∧
    ((¬ notify602 (n+1) ∧ notify602 n) ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold notify602
  omega

end Talmud.WhenTheLastOfTheFoodIsGone
