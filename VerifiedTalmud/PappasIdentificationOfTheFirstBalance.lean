import VerifiedTalmud.Catalog
/-! 89b:1. The aligned translation identifies the trade as blacksmithing. Preserve the single Aramaic occupational label. Check the boundary after the name. The preceding question supplies the scale and the response adds no numerical specification. -/
namespace Talmud.PappasIdentificationOfTheFirstBalance
open Catalog

def words : List String := ["אמר", "רב", "פפא", "דיגרומי"]

abbrev speaker := «rav-pappa»
abbrev answer := words.drop 3
abbrev attribution := words.take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "פפא", "דיגרומי"]) ∧
    (speaker = «rav-pappa» ∧ answer = ["דיגרומי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 3 = ["רב", "פפא", "דיגרומי"]) ∧
    (attribution.length = 3 ∧ words = attribution ++ ["דיגרומי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasIdentificationOfTheFirstBalance
