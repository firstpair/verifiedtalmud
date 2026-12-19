import VerifiedTalmud.Catalog
/-! 37b:7. Said. To the depths. -/
namespace Talmud.PalmToDepth
open Catalog

def words : List String := ["אמרי", "נהרדעי", "האי", "מאן", "דזבין", "דקלא", "לחבריה", "קני", "ליה", "משפוליה", "עד", "תהומא"]

abbrev depth5397 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמרי", "נהרדעי"]) ∧
    (depth5397 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["קני", "ליה", "משפוליה", "עד", "תהומא"]) ∧
    (depth5397 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PalmToDepth
