import VerifiedTalmud.Catalog
/-! 53b:1. Condemn. As condemn. -/
namespace Talmud.HeShallCondemn
open Catalog

def words : List String := ["ירשיע"]

abbrev word3802 : String := "condemn"

theorem textualCase  :
    ((words.drop 0).take 1 = ["ירשיע"]) ∧
    (word3802 = "condemn") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ירשיע"]) ∧
    (word3802 = "condemn") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeShallCondemn
