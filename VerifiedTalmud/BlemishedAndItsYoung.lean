import VerifiedTalmud.Catalog
/-! 114a:7. Listed. Listed. -/
namespace Talmud.BlemishedAndItsYoung
open Catalog

def words : List String := ["בעלי", "מומין", "וכו'", "אותו", "ואת", "בנו", "וכו':"]

abbrev listed4760 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["בעלי", "מומין", "וכו'"]) ∧
    (listed4760 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אותו", "ואת", "בנו", "וכו':"]) ∧
    (listed4760 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedAndItsYoung
