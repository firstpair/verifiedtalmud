import VerifiedTalmud.Catalog
/-! 126b:18. Use the short phrase on this page only. The aligned edition introduces it as a figure of speech. Establish the order of the numeral words without treating five as a numerical limit. -/
namespace Talmud.ShmuelsOpeningPairOfNumerals
open Catalog

def words : List String := ["ושמואל", "אמר", "ארבע", "וחמש"]

abbrev opening := words.take 2
abbrev pairWords := words.drop 2
abbrev speaker := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ושמואל", "אמר", "ארבע", "וחמש"]) ∧
    (speaker = «shmuel-(amora)» ∧ opening = ["ושמואל","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 2 = ["ארבע", "וחמש"]) ∧
    (pairWords = ["ארבע","וחמש"] ∧ opening ++ pairWords = words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelsOpeningPairOfNumerals
