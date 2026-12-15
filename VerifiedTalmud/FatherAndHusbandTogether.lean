import VerifiedTalmud.Catalog
/-! 66b:10. Her father and her husband together nullify her vows. The first flag marks the father’s nullification, the second the husband’s. Because they nullify together, neither alone nullifies her vows. -/
namespace Talmud.FatherAndHusbandTogether
open Catalog

def words : List String := ["מתני׳", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"]

abbrev nullified (father husband : Bool) : Bool := father && husband

theorem textualCase  :
    ((words.drop 1).take 4 = ["נערה", "המאורסה", "אביה", "ובעלה"]) ∧
    (nullified true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f h : Bool) :
    ((words.drop 5).take 2 = ["מפירין", "נדריה"]) ∧
    (nullified f false = false ∧ nullified false h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.FatherAndHusbandTogether
