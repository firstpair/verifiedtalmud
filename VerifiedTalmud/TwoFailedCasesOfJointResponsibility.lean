import VerifiedTalmud.Catalog
/-! 51a:16. The objection assigns responsibility to the actual digger. The two fields track the principals alone. In the second proposed case only the second partner bears the liability under discussion. Neither example establishes liability for both. -/
namespace Talmud.TwoFailedCasesOfJointResponsibility
open Catalog

def words : List String := ["אי", "דשוו", "שליח", "תרוייהו", "ואמרי", "ליה", "זיל", "כרי", "לן", "ואזל", "כרה", "להו", "אין", "שליח", "לדבר", "עבירה", "ואי", "דכרה", "האי", "חמשה", "והאי", "חמשה", "נסתלקו", "להו", "מעשה", "ראשון"]

abbrev liable132 (delegated : Bool) := if delegated then (false,false) else (false,true)

theorem textualCase  :
    ((words.drop 12).take 4 = ["אין", "שליח", "לדבר", "עבירה"]) ∧
    (liable132 true = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 16).take 10 = ["ואי", "דכרה", "האי", "חמשה", "והאי", "חמשה", "נסתלקו", "להו", "מעשה", "ראשון"]) ∧
    (((liable132 d).1 && (liable132 d).2) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoFailedCasesOfJointResponsibility
