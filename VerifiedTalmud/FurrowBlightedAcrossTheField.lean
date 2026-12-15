import VerifiedTalmud.Catalog
/-! 105b:16. If one furrow across the whole field was blighted, does it divide the field? The first flag is a blighted furrow; the second that it runs across the whole field. Ulla reported that they raised these questions in the West. -/
namespace Talmud.FurrowBlightedAcrossTheField
open Catalog

def words : List String := ["אמר", "עולא", "בעו", "במערבא", "נשדף", "תלם", "אחד", "על", "פני", "כולה", "מאי", "נשתייר", "תלם", "אחד", "על", "פני", "כולה", "מהו", "אפסיקא", "בירא", "מאי", "אספסתא"]

abbrev countsAsSeparate (blightedFurrow acrossWholeField : Bool) : Bool := blightedFurrow && acrossWholeField
abbrev askedInWest : Person := «ulla»

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 7 = ["נשדף", "תלם", "אחד", "על", "פני", "כולה", "מאי"]) ∧
    (countsAsSeparate true true = true ∧ countsAsSeparate b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 4 = ["אמר", "עולא", "בעו", "במערבא"]) ∧
    (askedInWest = «ulla» ∧ countsAsSeparate true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FurrowBlightedAcrossTheField
