import VerifiedTalmud.Catalog
/-! 15a:4–5. While a slave. Does not expound. -/
namespace Talmud.SlaveSlaveExposition
open Catalog

def paragraph4 : List String := ["ואידך", "מיבעי", "ליה", "עד", "שיאמר", "כשהוא", "עבד"]
def paragraph5 : List String := ["ואידך", "מעבד", "העבד", "נפקא", "ואידך", "עבד", "העבד", "לא", "דריש"]

def words : List String := paragraph4 ++ paragraph5
abbrev expounds4609 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 4 = ["עד", "שיאמר", "כשהוא", "עבד"]) ∧
    (expounds4609 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ואידך", "עבד", "העבד", "לא", "דריש"]) ∧
    (expounds4609 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveSlaveExposition
