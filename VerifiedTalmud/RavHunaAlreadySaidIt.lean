import VerifiedTalmud.Catalog
/-! 55a:13. Each section of the city receives its own karpef. He already stated it once on a mishna; the Gemara asks what is new. -/
namespace Talmud.RavHunaAlreadySaidIt
open Catalog

def words : List String := ["ומאי", "קמ\"ל", "דנותנין", "קרפף", "לזו", "וקרפף", "לזו", "הא", "אמרה", "רב", "הונא", "חדא", "זימנא", "דתנן"]

abbrev areas2429 (sections : Nat) : Nat := sections

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 4 = ["הא", "אמרה", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 5 = ["דנותנין", "קרפף", "לזו", "וקרפף", "לזו"]) ∧
    (areas2429 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 7 = ["הא", "אמרה", "רב", "הונא", "חדא", "זימנא", "דתנן"]) ∧
    (areas2429 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHunaAlreadySaidIt
