import VerifiedTalmud.Catalog
/-! 83a:7. Read the coordinated terms as protracted labor and proscription, following the aligned translation. The repeated term for protracted labor introduces the first mishna citation. -/
namespace Talmud.TwoAdditionalRulingsOfShmuel
open Catalog

def words : List String := ["ושמואל", "אמר", "בקושי", "וקידוש", "קושי", "דתנן"]

abbrev topics := (words.drop 2).take 2
abbrev firstExplanation := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ושמואל", "אמר", "בקושי", "וקידוש"]) ∧
    (topics = ["בקושי","וקידוש"] ∧ topics.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 2 = ["קושי", "דתנן"]) ∧
    (firstExplanation = ["קושי","דתנן"] ∧ topics.head? = some "בקושי") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAdditionalRulingsOfShmuel
