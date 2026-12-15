import VerifiedTalmud.Catalog
/-! 47b:3. Keep the asimon in the first position and the minted coin as the object of acquisition. Separate Rav’s answer from the question. The passage reports his identification before later discussion. -/
namespace Talmud.RavAndTheBathhouseToken
open Catalog

def words : List String := ["אסימון", "קונה", "את", "המטבע", "וכו':", "מאי", "אסימון", "אמר", "רב", "מעות", "הניתנות", "בסימן", "לבית", "המרחץ"]

abbrev exchanged := words.take 4
abbrev gloss := words.drop 9

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אסימון", "קונה", "את", "המטבע"] ∧
     (words.drop 5).take 2 = ["מאי", "אסימון"]) ∧
    (exchanged = ["אסימון","קונה","את","המטבע"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["אמר", "רב", "מעות", "הניתנות", "בסימן", "לבית", "המרחץ"]) ∧
    (gloss.take 3 = ["מעות","הניתנות","בסימן"] ∧ gloss.drop 3 = ["לבית","המרחץ"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndTheBathhouseToken
