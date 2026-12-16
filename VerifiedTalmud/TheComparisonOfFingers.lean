import VerifiedTalmud.Catalog
/-! 112b:1. The aligned explanation compares the woman’s experience in two marriages. Use an ordinal scale solely to express the comparison. Either ordering gives inequality. The unfavorable comparison feared in context is a possibility. -/
namespace Talmud.TheComparisonOfFingers
open Catalog

def words : List String := ["שאין", "כל", "אצבעות", "שוות"]

abbrev unequal450 (a b : Nat) := a ≠ b

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 4 = ["שאין", "כל", "אצבעות", "שוות"]) ∧
    (unequal450 a b ↔ a < b ∨ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold unequal450
  omega

theorem consequence (a b : Nat) :
    ((words.drop 0).take 4 = ["שאין", "כל", "אצבעות", "שוות"]) ∧
    (unequal450 a b ↔ unequal450 b a) := by
  refine ⟨by decide, ?_⟩
  unfold unequal450
  omega

end Talmud.TheComparisonOfFingers
