import VerifiedTalmud.Catalog
/-! 38a:1. The stated concern is loss to the dishonest claimant. Model that loss and physical deterioration as independent facts. Take the second ruling as strong enough to entail the first in the Rabbis’ presentation. The converse need not follow. -/
namespace Talmud.TheFraudsLossAndTheOrderOfExamples
open Catalog

def words : List String := ["והא", "טעמא", "דרבי", "יוסי", "משום", "הפסד", "הרמאי", "הוא", "אלא", "תרוייהו", "לרבנן", "איצטריך", "ולא", "זו", "אף", "זו", "קתני:"]

abbrev deterrence (loss : Bool) := loss
abbrev ordered (first second : Prop) := second → first

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 6 = ["טעמא", "דרבי", "יוסי", "משום", "הפסד", "הרמאי"]) ∧
    (∃ loss damage : Bool, deterrence loss = true ∧ damage = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 9 = ["אלא", "תרוייהו", "לרבנן", "איצטריך", "ולא", "זו", "אף", "זו", "קתני:"]) ∧
    (ordered True False ∧ ¬ ordered False True) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFraudsLossAndTheOrderOfExamples
