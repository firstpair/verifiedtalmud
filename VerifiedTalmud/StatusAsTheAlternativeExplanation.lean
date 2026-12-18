import VerifiedTalmud.Catalog
/-! 114b:6. In this comparison the son is enslaved. Use true for freed status and model only the status difference invoked in the reply. The two variables denote sister and mother. Hold the son’s status fixed. In this explanation the contrasting outcomes depend on the two women having different statuses. -/
namespace Talmud.StatusAsTheAlternativeExplanation
open Catalog

def words : List String := ["התם", "גט", "שיחרור", "הוא", "דקא", "גרים", "דהא", "עבד", "בן", "משוחררת", "אחי", "שפחה", "יוכיח", "שמותר", "פרי", "עם", "פרי", "ואסור", "פרי", "עם", "האם"]

abbrev divided1931 (one other : Bool) := one != other

theorem textualCase (s m : Bool) :
    ((words.drop 0).take 6 = ["התם", "גט", "שיחרור", "הוא", "דקא", "גרים"] ∧
     (words.drop 7).take 6 = ["עבד", "בן", "משוחררת", "אחי", "שפחה", "יוכיח"]) ∧
    (divided1931 false s = false ∧ divided1931 false m = true ↔ s = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s m : Bool) :
    ((words.drop 13).take 8 = ["שמותר", "פרי", "עם", "פרי", "ואסור", "פרי", "עם", "האם"]) ∧
    (divided1931 false s ≠ divided1931 false m ↔ s ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.StatusAsTheAlternativeExplanation
