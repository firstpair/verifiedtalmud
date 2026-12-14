import VerifiedTalmud.Catalog
/-! 13b:7. Suppose a reader partitions the student’s 150 arguments into two groups, counting each exactly once. For the same partition, a cap of seventy-five forces equal sizes. The story does not itself classify the arguments. -/
namespace Talmud.YavnehArgumentPartition
open Catalog

def words : List String := ["תנא", "תלמיד", "ותיק", "היה", "ביבנה", "שהיה", "מטהר", "את", "השרץ", "במאה", "וחמשים", "טעמים"]

theorem textualCase (a b : Nat) :
    ((words.drop 9).take 3 = ["במאה", "וחמשים", "טעמים"]) ∧
    (a + b = 150 → 75 ≤ a ∨ 75 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 1).take 4 = ["תלמיד", "ותיק", "היה", "ביבנה"]) ∧
    (a + b = 150 → (a < 76 ∧ b < 76 ↔ a = 75 ∧ b = 75)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YavnehArgumentPartition
