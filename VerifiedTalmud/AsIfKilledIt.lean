import VerifiedTalmud.Catalog
/-! 41a:1. He killed it. Yes. -/
namespace Talmud.AsIfKilledIt
open Catalog

def words : List String := ["כמאן", "דקטלה", "דמי", "קמ\"ל"]

abbrev taught3777 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כמאן", "דקטלה", "דמי"]) ∧
    (taught3777 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["קמ\"ל"]) ∧
    (taught3777 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsIfKilledIt
