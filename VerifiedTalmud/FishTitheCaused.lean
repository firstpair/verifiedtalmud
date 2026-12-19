import VerifiedTalmud.Catalog
/-! 59a:1. They said. Grain tithe. -/
namespace Talmud.FishTitheCaused
open Catalog

def words : List String := ["אמרי", "מעשר", "דיגון", "הוא", "דקא", "גרים", "ליה"]

abbrev caused5287 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אמרי"]) ∧
    (caused5287 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["מעשר", "דיגון", "הוא", "דקא", "גרים", "ליה"]) ∧
    (caused5287 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishTitheCaused
