import VerifiedTalmud.Catalog
/-! 42a:5. The assessment calls the objection reasonable. The next paragraph still offers an answer. Use 42a:4 and 42a:6 as context. Compare Akiva’s broad exclusion from compensation with the possible restriction to forewarned oxen. -/
namespace Talmud.AkivasObjectionToASecondExemption
open Catalog

def words : List String := ["שפיר", "קאמר", "ר\"ע"]

abbrev objector := «rabbi-akiva»
abbrev excluded (broad forewarned : Bool) := broad || forewarned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["שפיר", "קאמר", "ר\"ע"]) ∧
    (objector = «rabbi-akiva» ∧ words.take 2 = ["שפיר","קאמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["שפיר", "קאמר", "ר\"ע"]) ∧
    (excluded true f ≠ excluded false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AkivasObjectionToASecondExemption
