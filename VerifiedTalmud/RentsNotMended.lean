import VerifiedTalmud.Catalog
/-! 26a:14. The flag says whether the verbal analogy applies. Rending here and rending for Elijah and Elisha, whose rent garments were never mended. -/
namespace Talmud.RentsNotMended
open Catalog

def words : List String := ["ולא", "מתאחין", "מנלן", "אתיא", "קריעה", "קריעה"]

abbrev mendable2374 (analogy : Bool) : Bool := !analogy

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולא", "מתאחין", "מנלן"]) ∧
    (mendable2374 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["אתיא", "קריעה", "קריעה"]) ∧
    (mendable2374 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RentsNotMended
