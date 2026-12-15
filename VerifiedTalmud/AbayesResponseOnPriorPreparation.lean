import VerifiedTalmud.Catalog
/-! 6a:14. The recipient is pronominal. The objection itself starts on 6b. For the objection introduced here and continued on 6b, distinguish prior fitness for human use from preparedness for dogs. Test the implication without making it a rule. -/
namespace Talmud.AbayesResponseOnPriorPreparation
open Catalog

def words : List String := ["אמר", "ליה", "אביי"]

abbrev carriesOver (previous newUse : Bool) := previous = true → newUse = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) ∧
    (words.take 2 = ["אמר","ליה"] ∧ words.drop 2 = ["אביי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) ∧
    (¬ carriesOver p d ↔ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.AbayesResponseOnPriorPreparation
