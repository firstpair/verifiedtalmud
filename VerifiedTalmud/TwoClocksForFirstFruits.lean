import VerifiedTalmud.Catalog
/-! 68b:26. The question continues on 69a. Rabba counts crop years, but wheat of the prior crop has already reached the altar this year as the omer. This alternative explanation of the omission blocks the proposed proof about the order of the offerings. -/
namespace Talmud.TwoClocksForFirstFruits
open Catalog

def words : List String := ["מי", "סברת"]

abbrev first721 (byAltar currentCrop alreadyOffered : Bool) := if byAltar then !alreadyOffered else currentCrop

theorem textualCase  :
    ((words.drop 0).take 2 = ["מי", "סברת"]) ∧
    (first721 false true true = true ∧ first721 true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c a : Bool) :
    ((words.drop 0).take 2 = ["מי", "סברת"]) ∧
    ((first721 false c a = true ∧ first721 true c a = false) ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.TwoClocksForFirstFruits
