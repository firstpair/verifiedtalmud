import VerifiedTalmud.Catalog
/-! 3b:12. The first flag says the change came after Ezra left, the second that the verses say otherwise. The objector, Rav Kahana, is left unnamed by the project convention. Same flags. It is a strong objection from a verse; without such a verse the corruption claim would stand. -/
namespace Talmud.DidHeTurnBadAfterEzraLeft
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "כהנא", "ומי", "החמיץ", "והכתיב"]

abbrev corrupted (afterEzraLeft versesSayOtherwise : Bool) : Bool := afterEzraLeft && !versesSayOtherwise

theorem textualCase (a : Bool) :
    ((words.drop 4).take 2 = ["ומי", "החמיץ"]) ∧
    (corrupted a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v : Bool) :
    ((words.drop 0).take 2 = ["מתקיף", "לה"]) ∧
    (corrupted true false = true ∧ corrupted false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DidHeTurnBadAfterEzraLeft
