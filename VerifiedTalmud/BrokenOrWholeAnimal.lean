import VerifiedTalmud.Catalog
/-! 2b:11. Count how far the seller stays attached: 0 for the damaged animal he parts with entirely, 1 for the whole one. All the more so, perhaps, for Rabbi Yehuda. -/
namespace Talmud.BrokenOrWholeAnimal
open Catalog

def words : List String := ["או", "דלמא", "ומה", "שבורה", "דפסקה", "מיניה", "וכל", "שכן", "שלמה", "דלא", "פסקה", "מיניה"]

abbrev permitted2440 (attached : Nat) : Bool := attached ≤ 1

theorem textualCase  :
    ((words.drop 2).take 4 = ["ומה", "שבורה", "דפסקה", "מיניה"]) ∧
    (permitted2440 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["וכל", "שכן", "שלמה", "דלא", "פסקה", "מיניה"]) ∧
    (permitted2440 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrokenOrWholeAnimal
