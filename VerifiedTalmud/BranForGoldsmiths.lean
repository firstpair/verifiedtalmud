import VerifiedTalmud.Catalog
/-! 80a:12. Measure. Goldsmith crucible. -/
namespace Talmud.BranForGoldsmiths
open Catalog

def words : List String := ["(סובין", "כדי", "ליתן", "על", "פי", "כור", "של", "צורפי", "זהב):"]

abbrev measure5434 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["(סובין"]) ∧
    (measure5434 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 8 = ["כדי", "ליתן", "על", "פי", "כור", "של", "צורפי", "זהב):"]) ∧
    (measure5434 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BranForGoldsmiths
