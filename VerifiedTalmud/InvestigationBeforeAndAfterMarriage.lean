import VerifiedTalmud.Catalog
/-! 71b:1. For a proposed marriage the family lacks a presumption and needs inquiry. For an existing marriage uncertainty alone does not compel separation. The second threshold is proof that the marriage is prohibited. The flag for uncertainty alone cannot supply that proof. -/
namespace Talmud.InvestigationBeforeAndAfterMarriage
open Catalog

def words : List String := ["כאן", "להשיאו", "אשה", "כאן", "להוציא", "אשה", "מידו"]

abbrev intervene677 (married uncertain proven : Bool) := if married then proven else uncertain

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאן", "להשיאו", "אשה"]) ∧
    (intervene677 false true false = true ∧ intervene677 true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u p : Bool) :
    ((words.drop 3).take 4 = ["כאן", "להוציא", "אשה", "מידו"]) ∧
    (intervene677 true u p = p) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

end Talmud.InvestigationBeforeAndAfterMarriage
