import VerifiedTalmud.Catalog
/-! 79b:4–7. Either a prior deficiency or a new prohibition suffices in this comparison. Compare alternative acts with the reading requiring both. -/
namespace Talmud.HayPartitionAndHabitualCarrying
open Catalog

def paragraph4 : List String := ["שניהן", "אסורין:", "שמע", "מינה", "דיורין", "הבאין", "בשבת", "אסורין"]
def paragraph5 : List String := ["דלמא", "דאימעט", "מאתמול:"]
def paragraph6 : List String := ["כיצד", "הוא", "עושה", "נועל", "את", "ביתו", "ומבטל", "רשותו:", "תרתי", "הכי", "קאמר", "או", "נועל", "את", "ביתו", "או", "מבטל", "את", "רשותו"]
def paragraph7 : List String := ["ואיבעית", "אימא", "לעולם", "תרתי", "כיון", "דדש", "ביה", "אתי", "לטלטולי:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev forbidden (prior newBan : Bool) := prior || newBan
abbrev remedy (habit lock waive : Bool) := if habit then lock && waive else lock || waive

theorem textualCase (b : Bool) :
    ((words.drop 2).take 6 = ["שמע", "מינה", "דיורין", "הבאין", "בשבת", "אסורין"] ∧
     (words.drop 8).take 3 = ["דלמא", "דאימעט", "מאתמול:"]) ∧
    (forbidden true b = true ∧ forbidden false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l w : Bool) :
    ((words.drop 22).take 8 = ["או", "נועל", "את", "ביתו", "או", "מבטל", "את", "רשותו"] ∧
     (words.drop 32).take 7 = ["לעולם", "תרתי", "כיון", "דדש", "ביה", "אתי", "לטלטולי:"]) ∧
    (remedy true l w ≠ remedy false l w ↔ l ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

end Talmud.HayPartitionAndHabitualCarrying
