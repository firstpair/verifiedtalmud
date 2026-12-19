import VerifiedTalmud.Catalog
/-! 44a:1. To pledge. No. -/
namespace Talmud.BorrowedToPledge
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "בשלוה", "על", "מנת", "למשכנו", "ולא", "משכנו:"]

abbrev pledged5260 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 4 = ["בשלוה", "על", "מנת", "למשכנו"]) ∧
    (pledged5260 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["ולא", "משכנו:"]) ∧
    (pledged5260 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedToPledge
