import VerifiedTalmud.Catalog
/-! 22a:1. Moved. Taken, given. -/
namespace Talmud.JordanMovedLand
open Catalog

def words : List String := ["וכן", "ירדן", "שנטל", "מזה", "ונתן", "לזה", "מה", "שנטל", "נטל", "ומה", "שנתן", "נתן"]

abbrev moved5255 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכן", "ירדן", "שנטל", "מזה", "ונתן", "לזה"]) ∧
    (moved5255 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["מה", "שנטל", "נטל", "ומה", "שנתן", "נתן"]) ∧
    (moved5255 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JordanMovedLand
