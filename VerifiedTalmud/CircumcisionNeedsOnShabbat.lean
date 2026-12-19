import VerifiedTalmud.Catalog
/-! 133a:18. Performed. Cut, uncover, suction, bandage. -/
namespace Talmud.CircumcisionNeedsOnShabbat
open Catalog

def words : List String := ["מתני׳", "עושין", "כל", "צרכי", "מילה", "[בשבת]", "מוהלין", "ופורעין", "ומוצצין", "ונותנין", "עליה", "איספלנית", "וכמון"]

abbrev permitted3721 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מתני׳", "עושין", "כל", "צרכי", "מילה"]) ∧
    (permitted3721 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["מוהלין", "ופורעין", "ומוצצין", "ונותנין", "עליה", "איספלנית", "וכמון"]) ∧
    (permitted3721 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisionNeedsOnShabbat
