import VerifiedTalmud.Catalog
/-! 10b:6. Follow the aligned explanation. Other birds congregate on the ledge so both tests can point away from the designated birds. Treat the ledge as a proposed explanation. The test compares the evidence and does not assign priority between rules. -/
namespace Talmud.AbayesLedgeAndTheNearestSource
open Catalog

def words : List String := ["כדאמר", "אביי", "בדף", "הכא", "נמי", "בדף:"]

abbrev teacher := «abaye»
abbrev conflict (majorityOutside nearestOutside : Bool) := majorityOutside != nearestOutside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["כדאמר", "אביי", "בדף", "הכא", "נמי", "בדף:"]) ∧
    (teacher = «abaye» ∧ conflict true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["הכא", "נמי", "בדף:"]) ∧
    (conflict true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AbayesLedgeAndTheNearestSource
