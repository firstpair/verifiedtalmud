import VerifiedTalmud.Catalog
/-! 33b:1. The flag says whether one follows Ḥanan. Ḥanan. -/
namespace Talmud.StatementOfHanan
open Catalog

def words : List String := ["דברי", "חנן", "היא"]

abbrev reimbursed3438 (hanan : Bool) : Bool := !hanan

theorem textualCase  :
    ((words.drop 0).take 1 = ["דברי"]) ∧
    (reimbursed3438 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["חנן", "היא"]) ∧
    (reimbursed3438 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatementOfHanan
