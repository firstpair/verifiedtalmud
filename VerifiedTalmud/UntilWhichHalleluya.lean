import VerifiedTalmud.Catalog
/-! 117b:5. Say. Difficulty. -/
namespace Talmud.UntilWhichHalleluya
open Catalog

def words : List String := ["ונימא", "עד", "הללויה", "וכי", "תימא", "דלא", "ידעינן", "הי", "הללויה", "ונימא", "עד", "הללויה", "שבצאת", "ישראל", "קשיא:"]

abbrev difficult4673 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ונימא", "עד", "הללויה"]) ∧
    (difficult4673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["ונימא", "עד", "הללויה", "שבצאת", "ישראל", "קשיא:"]) ∧
    (difficult4673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilWhichHalleluya
