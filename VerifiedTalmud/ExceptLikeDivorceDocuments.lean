import VerifiedTalmud.Catalog
/-! 10b:13. Teach. Like divorce documents. -/
namespace Talmud.ExceptLikeDivorceDocuments
open Catalog

def words : List String := ["ואב\"א", "תני", "חוץ", "מכגיטי", "נשים:"]

abbrev except4728 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואב\"א", "תני"]) ∧
    (except4728 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["חוץ", "מכגיטי", "נשים:"]) ∧
    (except4728 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExceptLikeDivorceDocuments
