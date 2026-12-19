import VerifiedTalmud.Catalog
/-! 72b:12. No. Watcher. -/
namespace Talmud.DayForDayWatcher
open Catalog

def words : List String := ["אלא", "אימא", "לבעול", "את", "הזבה", "זבה", "ס\"ד", "אלא", "אימא", "לבעול", "שומרת", "יום", "כנגד", "יום"]

abbrev watcher5686 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 2 = ["זבה", "ס\"ד"]) ∧
    (watcher5686 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["אלא", "אימא", "לבעול", "שומרת", "יום", "כנגד", "יום"]) ∧
    (watcher5686 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayForDayWatcher
