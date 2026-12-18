import VerifiedTalmud.Catalog
/-! 94b:13. A request to write. Let the Master write for me. -/
namespace Talmud.LetTheMasterWrite
open Catalog

def words : List String := ["א\"ל", "ונכתוב", "לי", "מר"]

abbrev request3089 : String := "write"

theorem textualCase  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (request3089 = "write") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ונכתוב", "לי", "מר"]) ∧
    (request3089 = "write") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetTheMasterWrite
