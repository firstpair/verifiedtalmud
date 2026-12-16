import VerifiedTalmud.Catalog
/-! 52a:9. Assume a valid designation or a timely food deposit at the proposed place. The traveler in this case may use words alone. Those remaining at home with food are treated as wealthy for this rule. A declaration cannot replace the food deposit for them. -/
namespace Talmud.TheTravelerAndThoseStillAtHome
open Catalog

def words : List String := ["איהו", "כיון", "דנפק", "ליה", "לאורחא", "הוה", "ליה", "עני", "והני", "עשירי", "נינהו"]

abbrev residence591 (traveler words food : Bool) := food || (traveler && words)

theorem textualCase (w f : Bool) :
    ((words.drop 0).take 8 = ["איהו", "כיון", "דנפק", "ליה", "לאורחא", "הוה", "ליה", "עני"]) ∧
    (residence591 true w f ≠ residence591 false w f ↔ w = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence (w f : Bool) :
    ((words.drop 8).take 3 = ["והני", "עשירי", "נינהו"]) ∧
    (residence591 false w f = f) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.TheTravelerAndThoseStillAtHome
