import VerifiedTalmud.Catalog
/-! 21a:7. Ravina. To him. -/
namespace Talmud.RavinaSaidToHim
open Catalog

def words : List String := ["אמר", "ליה"]

abbrev speaker3437 : String := "Ravina"

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    (speaker3437 = "Ravina") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["אמר", "ליה"]) ∧
    (speaker3437 = "Ravina") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaSaidToHim
