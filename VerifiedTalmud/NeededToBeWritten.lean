import VerifiedTalmud.Catalog
/-! 6b:29. Yes. Both. -/
namespace Talmud.NeededToBeWritten
open Catalog

def words : List String := ["ואיצטריך", "למיכתב"]

abbrev needed3647 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואיצטריך"]) ∧
    (needed3647 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["למיכתב"]) ∧
    (needed3647 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeededToBeWritten
