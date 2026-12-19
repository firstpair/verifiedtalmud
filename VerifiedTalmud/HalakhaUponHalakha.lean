import VerifiedTalmud.Catalog
/-! 37b:1. Yes. Halakha. -/
namespace Talmud.HalakhaUponHalakha
open Catalog

def words : List String := ["הלכתא", "אהלכתא"]

abbrev layered4620 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["הלכתא"]) ∧
    (layered4620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["אהלכתא"]) ∧
    (layered4620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaUponHalakha
