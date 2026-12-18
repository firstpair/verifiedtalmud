import VerifiedTalmud.Catalog
/-! 171b:14. The flag says whether receipts are written. No receipt is written, so that case cannot arise. -/
namespace Talmud.NoReceiptsWritten
open Catalog

def words : List String := ["קסבר", "אין", "כותבין", "שובר"]

abbrev receipt2492 (writesReceipts : Bool) : Bool := writesReceipts

theorem textualCase  :
    ((words.drop 0).take 1 = ["קסבר"]) ∧
    (receipt2492 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["אין", "כותבין", "שובר"]) ∧
    (receipt2492 false = false ∧ receipt2492 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoReceiptsWritten
