import VerifiedTalmud.Catalog
/-! 149b:3. The flag says whether the portions are equal; the question presses that it should, yet it is not. A large against a small one. -/
namespace Talmud.LotsForUnequalPortions
open Catalog

def words : List String := ["אי", "הכי", "מנה", "גדולה", "כנגד", "מנה", "קטנה", "נמי"]

abbrev permitted2477 (equal : Bool) : Bool := equal

theorem textualCase  :
    ((words.drop 0).take 8 = ["אי", "הכי", "מנה", "גדולה", "כנגד", "מנה", "קטנה", "נמי"]) ∧
    (permitted2477 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["מנה", "גדולה", "כנגד", "מנה", "קטנה"]) ∧
    (permitted2477 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LotsForUnequalPortions
