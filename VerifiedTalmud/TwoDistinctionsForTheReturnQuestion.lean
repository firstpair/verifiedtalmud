import VerifiedTalmud.Catalog
/-! 10a:1. Holding the husband’s status fixed as a non-priest, the proposed prohibition on return tracks willing participation. In the second answer both women were assaulted. The distinction turns on whether the husband is a priest. -/
namespace Talmud.TwoDistinctionsForTheReturnQuestion
open Catalog

def words : List String := ["באונס", "כאן", "ברצון", "ואיבעית", "אימא", "הא", "והא", "באונס", "ול\"ק", "כאן", "באשת", "כהן", "כאן", "באשת", "ישראל"]

abbrev barred398 (willing priest : Bool) := willing || priest

theorem textualCase (w : Bool) :
    ((words.drop 0).take 3 = ["באונס", "כאן", "ברצון"]) ∧
    (barred398 w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 5).take 3 = ["הא", "והא", "באונס"] ∧
     (words.drop 9).take 6 = ["כאן", "באשת", "כהן", "כאן", "באשת", "ישראל"]) ∧
    (barred398 false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoDistinctionsForTheReturnQuestion
