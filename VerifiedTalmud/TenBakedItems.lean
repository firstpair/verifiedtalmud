import VerifiedTalmud.Catalog
/-! 59a:6. Compare the uniform batches with the explicit half-and-half alternative for an oven offering. -/
namespace Talmud.TenBakedItems
open Catalog

def words : List String := ["עשר", "תנן", "לאפוקי", "מדרבי", "שמעון", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא", "קמ\"ל", "דלא"]

def batch (p : Person) (loaves wafers : Nat) :=
  loaves+wafers = 10 ∧ (loaves = 0 ∨ wafers = 0 ∨ (p = «shimon-bar-yochai» ∧ loaves = wafers))
theorem onlyMix (l w : Nat) : (batch «shimon-bar-yochai» l w ∧ ¬ batch «rav-pappa» l w) ↔ l = 5 ∧ w = 5 := by
  have h : «rav-pappa» ≠ «shimon-bar-yochai» := by decide
  simp [batch,h]; omega
theorem common (l w : Nat) :
    (batch «rav-pappa» l w ∧ batch «shimon-bar-yochai» l w) ↔ (l = 10 ∧ w = 0) ∨ (w = 10 ∧ l = 0) := by
  have h : «rav-pappa» ≠ «shimon-bar-yochai» := by decide
  simp [batch,h]; omega
theorem swap (l w : Nat) : batch «shimon-bar-yochai» l w ↔ batch «shimon-bar-yochai» w l := by
  simp [batch]; omega

end Talmud.TenBakedItems
