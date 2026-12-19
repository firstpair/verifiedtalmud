import VerifiedTalmud.Catalog
/-! 3b:1. Most. Most sacrifices. -/
namespace Talmud.MostSacrifices
open Catalog

def words : List String := ["ומאי", "זבחים", "רוב", "זבחים"]

abbrev most4363 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומאי", "זבחים"]) ∧
    (most4363 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["רוב", "זבחים"]) ∧
    (most4363 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MostSacrifices
