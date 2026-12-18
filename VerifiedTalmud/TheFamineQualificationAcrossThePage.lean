import VerifiedTalmud.Catalog
import VerifiedTalmud.ElishaDidNotIntercalateInFamine
/-! 12a:1. The phrase completes the prohibition begun at 11b:10. Use the following discussion’s test for an otherwise fitting year. Within the two-condition model the decision alone leaves two possible explanations. -/
namespace Talmud.TheFamineQualificationAcrossThePage
open Catalog

def words : List String := ["בשני", "רעבון"]

abbrev extend1707 := Talmud.ElishaDidNotIntercalateInFamine.intercalate

theorem textualCase (y : Bool) :
    ((words.drop 0).take 2 = ["בשני", "רעבון"]) ∧
    (extend1707 y false ≠ extend1707 y true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y f : Bool) :
    ((words.drop 0).take 2 = ["בשני", "רעבון"]) ∧
    (extend1707 y f = false ↔ y = false ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases f <;> decide

end Talmud.TheFamineQualificationAcrossThePage
