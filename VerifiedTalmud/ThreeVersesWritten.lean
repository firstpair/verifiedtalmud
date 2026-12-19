import VerifiedTalmud.Catalog
/-! 9a:24. Yes. Written. -/
namespace Talmud.ThreeVersesWritten
open Catalog

def words : List String := ["אלא", "תלתא", "קראי", "כתיבי"]

abbrev verses3892 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "תלתא"]) ∧
    (verses3892 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["קראי", "כתיבי"]) ∧
    (verses3892 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVersesWritten
