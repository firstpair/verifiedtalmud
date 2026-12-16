import VerifiedTalmud.Catalog
/-! 43b:1. The names designate the two hypothetical brothers. The first implication excludes a second effective bond. Neither alternative allows two effective betrothals. The implications alone do not establish existence. -/
namespace Talmud.MutuallyExclusiveBetrothalsOfTheBrothers
open Catalog

def words : List String := ["ואין", "אני", "קורא", "בה", "אשת", "שני", "מתים", "מה", "נפשך", "אי", "קדושי", "דראובן", "קדושין", "קדושי", "דשמעון", "לאו", "קדושין", "ואי", "קדושי", "דשמעון", "קדושין", "קדושי", "דראובן", "לאו", "קדושין"]

abbrev alternatives417 (r s : Bool) := (r = true → s = false) ∧ (s = true → r = false)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 7 = ["ואין", "אני", "קורא", "בה", "אשת", "שני", "מתים"] ∧
     (words.drop 9).take 8 = ["אי", "קדושי", "דראובן", "קדושין", "קדושי", "דשמעון", "לאו", "קדושין"]) ∧
    (alternatives417 true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r s : Bool) :
    ((words.drop 17).take 8 = ["ואי", "קדושי", "דשמעון", "קדושין", "קדושי", "דראובן", "לאו", "קדושין"]) ∧
    (alternatives417 r s ↔ ¬ (r = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.MutuallyExclusiveBetrothalsOfTheBrothers
