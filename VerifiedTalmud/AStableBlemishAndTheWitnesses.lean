import VerifiedTalmud.Catalog
/-! 28b:2–3. Consider a single observed blemish. The mixed hypothesis admits both outcomes for this animal. Assume otherwise credible witnesses. The question is conditional and leaves the underlying hypothesis open. -/
namespace Talmud.AStableBlemishAndTheWitnesses
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "מפני", "המשתנין", "וכולהו", "משתני", "או", "דלמא", "איכא", "דמשתני", "ואיכא", "דלא", "משתני"]
def paragraph3 : List String := ["למאי", "נפקא", "מינה", "לאכחושי", "סהדי", "אי", "אמרת", "כולהו", "משתני", "שקרי", "נינהו", "ואי", "אמרת", "איכא", "דמשתני", "ואיכא", "דלא", "משתני", "סמכינן", "עלייהו", "מאי"]

def words : List String := paragraph2 ++ paragraph3
abbrev possible (allChange stable : Bool) := !(allChange && stable)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 4 = ["מפני", "המשתנין", "וכולהו", "משתני"] ∧
     (words.drop 8).take 5 = ["איכא", "דמשתני", "ואיכא", "דלא", "משתני"]) ∧
    ((possible true s ≠ possible false s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 6 = ["אי", "אמרת", "כולהו", "משתני", "שקרי", "נינהו"] ∧
     (words.drop 31).take 2 = ["סמכינן", "עלייהו"]) ∧
    (possible a true = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AStableBlemishAndTheWitnesses
