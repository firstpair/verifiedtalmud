import VerifiedTalmud.Catalog
/-! 54b:1. Yes. The first man. -/
namespace Talmud.GarmentOfFirstMan
open Catalog

def words : List String := ["בגדו", "של", "אדם", "הראשון"]

abbrev created4061 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בגדו"]) ∧
    (created4061 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["של", "אדם", "הראשון"]) ∧
    (created4061 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentOfFirstMan
