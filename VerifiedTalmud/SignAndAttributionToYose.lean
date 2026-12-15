import VerifiedTalmud.Catalog
/-! 58a:14. Separate the question about the sign from the identification of the opinion. Read the final citation formula as the introduction to further evidence. -/
namespace Talmud.SignAndAttributionToYose
open Catalog

def words : List String := ["ומאי", "סימנא", "רבי", "יוסי", "היא", "דתניא"]

abbrev question := words.take 2
abbrev attribution := (words.drop 2).take 3
abbrev evidenceLead := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ומאי", "סימנא", "רבי", "יוסי", "היא"]) ∧
    (question = ["ומאי","סימנא"] ∧ attribution = ["רבי","יוסי","היא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 1 = ["דתניא"]) ∧
    (evidenceLead = ["דתניא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignAndAttributionToYose
